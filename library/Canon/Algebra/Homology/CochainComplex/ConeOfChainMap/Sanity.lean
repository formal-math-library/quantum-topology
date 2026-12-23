import Canon.Algebra.Homology.CochainComplex.ConeOfChainMap
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Tests for `CochainComplex.coneOfChainMap`

The differential is computed on the two summands and into the two summands, which gives the four
matrix entries `-d_M`, `f`, `0`, `d_N`. The second summand includes `N` as a subcomplex, the
first summand projects onto the shifted complex `M⟦1⟧`, the map followed by the inclusion is
null-homotopic, the cone of the zero map is the direct sum of `M⟦1⟧` and `N`, the cone of an
identity map has a contracting homotopy, the cone of a map of complexes that vanish outside a
range vanishes outside a range, and the cone is isomorphic to Mathlib's
`CochainComplex.mappingCone`.
-/

namespace CochainComplex.coneOfChainMap

open CategoryTheory CategoryTheory.Limits

variable {S : Type*} [Category S] [Preadditive S] [HasBinaryBiproducts S]
  {M N : CochainComplex S ℤ} (f : M ⟶ N)

/-! ### The summands in each degree -/

/-- The inclusion of `M^{i+1}` into the degree `i` part of the cone. -/
noncomputable def inl (i : ℤ) : M.X (i + 1) ⟶ (coneOfChainMap f).X i :=
  (biprod.inl : M.X (i + 1) ⟶ M.X (i + 1) ⊞ N.X i)

/-- The inclusion of `N^i` into the degree `i` part of the cone. -/
noncomputable def inr (i : ℤ) : N.X i ⟶ (coneOfChainMap f).X i :=
  (biprod.inr : N.X i ⟶ M.X (i + 1) ⊞ N.X i)

/-- The projection of the degree `i` part of the cone onto `M^{i+1}`. -/
noncomputable def fst (i : ℤ) : (coneOfChainMap f).X i ⟶ M.X (i + 1) :=
  (biprod.fst : M.X (i + 1) ⊞ N.X i ⟶ M.X (i + 1))

/-- The projection of the degree `i` part of the cone onto `N^i`. -/
noncomputable def snd (i : ℤ) : (coneOfChainMap f).X i ⟶ N.X i :=
  (biprod.snd : M.X (i + 1) ⊞ N.X i ⟶ N.X i)

/-- The degree `i` part of the cone is the biproduct of `M^{i+1}` and `N^i`: the four maps satisfy
the biproduct relations. -/
theorem biproduct_relations (i : ℤ) :
    inl f i ≫ fst f i = 𝟙 _ ∧ inl f i ≫ snd f i = 0 ∧ inr f i ≫ fst f i = 0 ∧
      inr f i ≫ snd f i = 𝟙 _ ∧ fst f i ≫ inl f i + snd f i ≫ inr f i = 𝟙 _ :=
  ⟨biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, biprod.total⟩

/-! ### The differential -/

/-- The differential of the cone in terms of the summands. -/
theorem d_eq (i : ℤ) :
    (coneOfChainMap f).d i (i + 1) =
      fst f i ≫ (-M.d (i + 1) (i + 1 + 1) ≫ inl f (i + 1) + f.f (i + 1) ≫ inr f (i + 1)) +
        snd f i ≫ N.d i (i + 1) ≫ inr f (i + 1) := by
  unfold coneOfChainMap inl inr fst snd
  simp only [CochainComplex.of_d]
  ext <;> simp

/-- The first component of `d (m, n)` is `-d m`. -/
theorem d_fst (i : ℤ) :
    (coneOfChainMap f).d i (i + 1) ≫ fst f (i + 1) = -fst f i ≫ M.d (i + 1) (i + 1 + 1) := by
  obtain ⟨h1, -, h3, -, -⟩ := biproduct_relations f (i + 1)
  simp [d_eq, h1, h3]

/-- The second component of `d (m, n)` is `f m + d n`. -/
theorem d_snd (i : ℤ) :
    (coneOfChainMap f).d i (i + 1) ≫ snd f (i + 1) =
      fst f i ≫ f.f (i + 1) + snd f i ≫ N.d i (i + 1) := by
  obtain ⟨-, h2, -, h4, -⟩ := biproduct_relations f (i + 1)
  simp [d_eq, h2, h4]

/-- The matrix entry of the differential from `M^{i+1}` to `M^{i+2}` is `-d_M`. -/
theorem inl_d_fst (i : ℤ) :
    inl f i ≫ (coneOfChainMap f).d i (i + 1) ≫ fst f (i + 1) = -M.d (i + 1) (i + 1 + 1) := by
  obtain ⟨h1, -, -, -, -⟩ := biproduct_relations f i
  rw [d_fst, Preadditive.comp_neg, ← Category.assoc, h1, Category.id_comp]

/-- The matrix entry of the differential from `M^{i+1}` to `N^{i+1}` is `f`. -/
theorem inl_d_snd (i : ℤ) :
    inl f i ≫ (coneOfChainMap f).d i (i + 1) ≫ snd f (i + 1) = f.f (i + 1) := by
  obtain ⟨h1, h2, -, -, -⟩ := biproduct_relations f i
  rw [d_snd, Preadditive.comp_add, ← Category.assoc, h1, Category.id_comp, ← Category.assoc, h2,
    zero_comp, add_zero]

/-- The matrix entry of the differential from `N^i` to `M^{i+2}` is `0`. -/
theorem inr_d_fst (i : ℤ) :
    inr f i ≫ (coneOfChainMap f).d i (i + 1) ≫ fst f (i + 1) = 0 := by
  obtain ⟨-, -, h3, -, -⟩ := biproduct_relations f i
  rw [d_fst, Preadditive.comp_neg, ← Category.assoc, h3, zero_comp, neg_zero]

/-- The matrix entry of the differential from `N^i` to `N^{i+1}` is `d_N`. -/
theorem inr_d_snd (i : ℤ) :
    inr f i ≫ (coneOfChainMap f).d i (i + 1) ≫ snd f (i + 1) = N.d i (i + 1) := by
  obtain ⟨-, -, h3, h4, -⟩ := biproduct_relations f i
  rw [d_snd, Preadditive.comp_add, ← Category.assoc, h3, zero_comp, zero_add, ← Category.assoc, h4,
    Category.id_comp]

/-! ### First properties -/

/-- The inclusions of the second summands form a chain map from `N` to the cone. -/
noncomputable def inclusion : N ⟶ coneOfChainMap f where
  f i := inr f i
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    obtain ⟨-, -, h3, h4, -⟩ := biproduct_relations f i
    rw [d_eq, Preadditive.comp_add, ← Category.assoc, h3, zero_comp, zero_add, ← Category.assoc, h4,
      Category.id_comp]

/-- The second summands are a subcomplex: the inclusions of `N^i` commute with the
differentials. -/
theorem inr_d (i : ℤ) :
    inr f i ≫ (coneOfChainMap f).d i (i + 1) = N.d i (i + 1) ≫ inr f (i + 1) :=
  (inclusion f).comm i (i + 1)

/-- The map `f` followed by the inclusion of `N` is null-homotopic: the inclusions `m ↦ (m, 0)`
of `M^{i+1}` into degree `i` are a homotopy `h` with `d h + h d = (0, f)`. -/
theorem inl_d_add_d_inl (i : ℤ) :
    inl f i ≫ (coneOfChainMap f).d i (i + 1) + M.d (i + 1) (i + 1 + 1) ≫ inl f (i + 1) =
      f.f (i + 1) ≫ inr f (i + 1) := by
  obtain ⟨h1, h2, -, -, -⟩ := biproduct_relations f i
  rw [d_eq, Preadditive.comp_add, ← Category.assoc, h1, Category.id_comp, ← Category.assoc, h2,
    zero_comp, add_zero]
  simp

/-- The projections onto the first summands form a chain map from the cone to the shifted
complex `M⟦1⟧`, which is `M^{i+1}` in degree `i` with the differential `-d_M`. -/
noncomputable def projection : coneOfChainMap f ⟶ M⟦(1 : ℤ)⟧ where
  f i := fst f i
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have h : (M⟦(1 : ℤ)⟧).d i (i + 1) = -M.d (i + 1) (i + 1 + 1) := by
      rw [CochainComplex.shiftFunctor_obj_d']
      simp
    exact (congrArg (fst f i ≫ ·) h).trans ((Preadditive.comp_neg _ _).trans (d_fst f i).symm)

/-- The inclusion of `N` followed by the projection onto `M⟦1⟧` is zero. -/
theorem inclusion_comp_projection : inclusion f ≫ projection f = 0 := by
  ext i
  exact (biproduct_relations f i).2.2.1

/-- The cone of the zero map is the direct sum of `M⟦1⟧` and `N`: its differential is
`(m, n) ↦ (-d m, d n)`. -/
theorem d_zero (M N : CochainComplex S ℤ) (i : ℤ) :
    (coneOfChainMap (0 : M ⟶ N)).d i (i + 1) =
      fst 0 i ≫ (-M.d (i + 1) (i + 1 + 1)) ≫ inl 0 (i + 1) +
        snd 0 i ≫ N.d i (i + 1) ≫ inr 0 (i + 1) := by
  rw [d_eq]
  simp

/-- The cone of an identity map is contractible: the maps `(m, n) ↦ (n, 0)` from degree `i + 1`
to degree `i` are a contracting homotopy `s`, that is `d s + s d = 1`. -/
theorem contraction_id (M : CochainComplex S ℤ) (i : ℤ) :
    (coneOfChainMap (𝟙 M)).d (i + 1) (i + 1 + 1) ≫ snd (𝟙 M) (i + 1 + 1) ≫ inl (𝟙 M) (i + 1) +
        (snd (𝟙 M) (i + 1) ≫ inl (𝟙 M) i) ≫ (coneOfChainMap (𝟙 M)).d i (i + 1) =
      𝟙 ((coneOfChainMap (𝟙 M)).X (i + 1)) := by
  obtain ⟨h1, h2, -, -, -⟩ := biproduct_relations (𝟙 M) i
  obtain ⟨-, -, -, -, h5⟩ := biproduct_relations (𝟙 M) (i + 1)
  rw [← Category.assoc, d_snd, d_eq (𝟙 M) i]
  simp only [HomologicalComplex.id_f, Category.comp_id, Category.id_comp, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg, reassoc_of% h1,
    reassoc_of% h2, zero_comp, comp_zero, add_zero]
  rw [← h5]
  abel

/-- If `M^{i+1}` and `N^i` are zero, the cone is zero in degree `i`. -/
theorem isZero_X (i : ℤ) (hM : IsZero (M.X (i + 1))) (hN : IsZero (N.X i)) :
    IsZero ((coneOfChainMap f).X i) := by
  obtain ⟨-, -, -, -, h5⟩ := biproduct_relations f i
  rw [IsZero.iff_id_eq_zero, ← h5, hM.eq_of_tgt (fst f i) 0, hN.eq_of_tgt (snd f i) 0, zero_comp,
    zero_comp, add_zero]

/-- The cone of a chain map of complexes that vanish outside the degrees `a, …, b` vanishes
outside the degrees `a - 1, …, b`: cones of chain maps of bounded complexes are bounded. -/
theorem isZero_X_of_bounded (a b : ℤ) (hM : ∀ i, i < a ∨ b < i → IsZero (M.X i))
    (hN : ∀ i, i < a ∨ b < i → IsZero (N.X i)) (i : ℤ) (hi : i < a - 1 ∨ b < i) :
    IsZero ((coneOfChainMap f).X i) :=
  isZero_X f i (hM (i + 1) (by omega)) (hN i (by omega))

/-! ### Comparison with Mathlib -/

/-- The cone is isomorphic, as a cochain complex, to Mathlib's mapping cone of the same map. -/
noncomputable def isoMappingCone : coneOfChainMap f ≅ CochainComplex.mappingCone f :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦
      { hom := fst f i ≫ (mappingCone.inl f).v (i + 1) i (by omega) +
          snd f i ≫ (mappingCone.inr f).f i
        inv := (mappingCone.fst f).1.v i (i + 1) rfl ≫ inl f i +
          (mappingCone.snd f).v i i (add_zero i) ≫ inr f i
        hom_inv_id := by
          obtain ⟨-, -, -, -, h5⟩ := biproduct_relations f i
          simp [h5]
        inv_hom_id := by
          obtain ⟨h1, h2, h3, h4, -⟩ := biproduct_relations f i
          simp [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4,
            mappingCone.id_X] })
    (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      obtain ⟨h1, h2, h3, h4, -⟩ := biproduct_relations f (i + 1)
      simp [d_eq, reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4,
        mappingCone.inl_v_d f (i + 1) i (i + 1 + 1) (by omega) (by omega)]
      abel)

end CochainComplex.coneOfChainMap
