import Canon.AlgebraicTopology.CellularHomology.Axiomatic

open CategoryTheory Limits Opposite Topology TopPair
open scoped TensorProduct

universe u

noncomputable section

/-- The unique map out of an empty space. -/
def TopCat.emptyMap (Y Z : TopCat.{u}) (h : IsEmpty Y) : Y ⟶ Z :=
  TopCat.ofHom ⟨fun y => h.elim y, ⟨fun s _ => by
    convert isOpen_empty
    exact Set.eq_empty_of_isEmpty _⟩⟩

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] (K : Set X) [CWComplex K]

/-- The vertices (closed `0`-cells) of a CW complex lie in its `0`-skeleton `X⁰`. -/
theorem closedCell_zero_subset_skeletalFiltration (i : RelCWComplex.cell K 0) :
    RelCWComplex.closedCell 0 i ⊆ skeletalFiltration K 0 := by
  show _ ⊆ (RelCWComplex.skeletonLT K ((0 + 1 : ℤ).toNat : ℕ∞) : Set X)
  simpa using RelCWComplex.closedCell_subset_skeletonLT (C := K) 0 i

/-- `Xⁿ = ∅` for `n < 0`. -/
theorem skeletalFiltration_of_neg {n : ℤ} (hn : n < 0) : skeletalFiltration K n = ∅ := by
  have h : (n + 1).toNat = 0 := by omega
  show (RelCWComplex.skeletonLT K ((n + 1).toNat : ℕ∞) : Set X) = ∅
  rw [h, Nat.cast_zero]
  exact CWComplex.skeletonLT_zero_eq_empty

end Topology.CWComplex

namespace TopPair.HomologyPretheory

variable {C : Type*} [Category C] [HasZeroMorphisms C]
  (HP : HomologyPretheory.{u} C (ComplexShape.down ℤ))
  {X : Type u} [TopologicalSpace X] [T2Space X] (K : Set X) [CWComplex K]

/-- The cellular boundary `d : C_{n+1} → C_n` is `∂ : H_{n+1}(Xⁿ⁺¹, Xⁿ) → H_n(Xⁿ)` followed by
`H_n(Xⁿ) → H_n(Xⁿ, Xⁿ⁻¹)`, with no sign. -/
theorem cellularChainComplex_d (hd : _) (n : ℤ) :
    (HP.cellularChainComplex K hd).d (n + 1) n =
      ((HP.δ (n + 1) n).app (ofFiltration (CWComplex.skeletalFiltration K) (n + 1)) ≫
        (HP.iso n).hom.app _) ≫
        (HP.Hₚ n).map (incl.map (TopCat.subsetInclusion
          ((CWComplex.skeletalFiltration K).monotone (by omega : n + 1 - 1 ≤ n)))) ≫
        (HP.Hₚ n).map (TopPair.j (ofFiltration (CWComplex.skeletalFiltration K) n)) :=
  by
    simp only [cellularChainComplex, ChainComplex.of, ChainComplex.of_d]
    rw [NatTrans.comp_app, CategoryTheory.Functor.map_comp]
    rfl

end TopPair.HomologyPretheory

namespace CohomologyTheory

variable (T : CohomologyTheory.{u})

/-- `Aⁿ(X, Y) = 0` when `X = ∅`: the pair is a retract of `(∐_∅, ∅)`, and additivity over the
empty family gives `Aⁿ(∐_∅) = 0`. -/
theorem subsingleton_of_isEmpty (n : ℤ) (P : TopPair.{u}) (hP : IsEmpty P.fst) :
    Subsingleton ((T.A n).obj (op P)) := by
  let Y : PEmpty.{u + 1} → TopCat.{u} := fun i => i.elim
  have hQ : Subsingleton ((T.A n).obj (op (incl.obj (TopCat.of (Σ i, Y i))))) :=
    ⟨fun _ _ => (T.additive n PEmpty Y).1 (funext fun i => i.elim)⟩
  have hS : IsEmpty P.snd := ⟨fun x => hP.elim (P.map x)⟩
  have hE0 : IsEmpty (TopCat.of (Σ i, Y i)) := ⟨fun x => x.1.elim⟩
  let g : P ⟶ incl.obj (TopCat.of (Σ i, Y i)) :=
    TopPair.ofHom (TopCat.emptyMap _ _ hP) (TopCat.emptyMap _ _ hS) (by ext x; exact hS.elim x)
  let k : incl.obj (TopCat.of (Σ i, Y i)) ⟶ P :=
    TopPair.ofHom (TopCat.emptyMap _ _ hE0) (TopCat.isInitialPEmpty.to _)
      (TopCat.isInitialPEmpty.hom_ext _ _)
  have e : (T.A n).map k.op ≫ (T.A n).map g.op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, show g ≫ k = 𝟙 P from MorphismProperty.Arrow.Hom.ext
      (by ext x; exact hS.elim x) (by ext x; exact hP.elim x), op_id,
      CategoryTheory.Functor.map_id]
  refine ⟨fun a b => ?_⟩
  have e2 : ∀ c, ((T.A n).map g.op).hom (((T.A n).map k.op).hom c) = c := fun c => by
    simpa using ConcreteCategory.congr_hom e c
  rw [← e2 a, ← e2 b, @Subsingleton.elim _ hQ (((T.A n).map k.op).hom a)]

variable {X : Type u} [TopologicalSpace X] [T2Space X] (K : Set X) [CWComplex K]

/-- The cellular coboundary `d : Cⁿ → Cⁿ⁺¹` is `Aⁿ(Xⁿ, Xⁿ⁻¹) → Aⁿ(Xⁿ)` followed by
`δ : Aⁿ(Xⁿ) → Aⁿ⁺¹(Xⁿ⁺¹, Xⁿ)`, with no sign. -/
theorem cellularCochainComplex_d (n : ℤ) :
    (T.cellularCochainComplex K).d n (n + 1) =
      ((T.A n).map (TopPair.j (ofFiltration (CWComplex.skeletalFiltration K) n)).op ≫
        (T.A n).map (incl.map (TopCat.subsetInclusion
          ((CWComplex.skeletalFiltration K).monotone (by omega : n + 1 - 1 ≤ n)))).op) ≫
        (T.δ n).app (op (ofFiltration (CWComplex.skeletalFiltration K) (n + 1))) :=
  by
    simp only [cellularCochainComplex, filtrationCochainComplex, CochainComplex.of,
      CochainComplex.of_d]
    rw [op_comp, CategoryTheory.Functor.map_comp]

/-- The cellular cochains vanish in negative degrees (`Xⁿ = ∅` for `n < 0`). -/
theorem cellularCochainComplex_X_subsingleton {n : ℤ} (hn : n < 0) :
    Subsingleton ((T.cellularCochainComplex K).X n) :=
  T.subsingleton_of_isEmpty n _
    ⟨fun x => by simpa [CWComplex.skeletalFiltration_of_neg K hn] using x.2⟩

/-- `C^*(X, ∅) ≅ C^*(X)`: relative cochains of the empty subcomplex are all cochains. -/
theorem relativeCellularCochains_of_empty (A : RelCWComplex.Subcomplex K)
    (hA : (A : Set X) = ∅) :
    Nonempty (T.relativeCellularCochains K A ≅ T.cellularCochainComplex K) := by
  have hz : T.restrictionCochainMap K A = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    have hs := T.subsingleton_of_isEmpty n
      (ofFiltration (CWComplex.subspaceFiltration K A) n)
      ⟨fun x => by simpa [CWComplex.subspaceFiltration, hA] using x.2⟩
    ext x; exact @Subsingleton.elim _ hs _ _
  show Nonempty (kernel (T.restrictionCochainMap K A) ≅ T.cellularCochainComplex K)
  exact ⟨Iso.mk (kernel.ι _) (kernel.lift _ (𝟙 _) (by rw [hz, comp_zero])) (equalizer.hom_ext (by simp))
    (by simp)⟩

/-- The reduced cochains are a subcomplex of the cochains annihilated by restriction to the
base vertex `{x₀} ∩ Xⁿ`. -/
theorem reducedCellularCochains_restrict (x₀ : CWComplex.skeletalFiltration K 0) :
    ∃ ι : T.reducedCellularCochains K x₀ ⟶ T.cellularCochainComplex K,
      Mono ι ∧ ι ≫ T.restrictionCochainMap K {x₀.1} = 0 :=
  ⟨kernel.ι _, equalizer.ι_mono, kernel.condition _⟩

end CohomologyTheory

namespace TopCat

variable {X : Type u} [TopologicalSpace X]

/-- `{A, B}` is excisive whenever `B ⊆ A`: then `S_*(A) + S_*(B) = S_*(A ∪ B)`. -/
theorem isExcisiveCouple_of_subset {A B : Set X} (h : B ⊆ A) : IsExcisiveCouple A B := by
  have hi : IsIso (subsetInclusion (s := A) (t := A ∪ B) Set.subset_union_left) :=
    ⟨⟨subsetInclusion (s := A ∪ B) (t := A) (Set.union_subset le_rfl h),
      by ext; rfl, by ext; rfl⟩⟩
  unfold IsExcisiveCouple
  intro S
  let f := biprod.desc (S.map (subsetInclusion (s := A) (t := A ∪ B) Set.subset_union_left))
    (S.map (subsetInclusion (s := B) (t := A ∪ B) Set.subset_union_right))
  have : Epi f := epi_of_epi_fac (biprod.inl_desc _ _)
  have : Epi (image.ι f) := epi_of_epi_fac (image.fac f)
  have : IsIso (image.ι f) := isIso_of_mono_of_epi _
  show QuasiIso (image.ι f)
  infer_instance

/-- `{A, A}` is an excisive couple. -/
theorem isExcisiveCouple_self (A : Set X) : IsExcisiveCouple A A :=
  isExcisiveCouple_of_subset subset_rfl

/-- `{A, ∅}` is an excisive couple. -/
theorem isExcisiveCouple_empty (A : Set X) : IsExcisiveCouple A ∅ :=
  isExcisiveCouple_of_subset (Set.empty_subset A)

end TopCat

namespace ChainComplex

variable {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℤ)
  (D : C ⟶ HomologicalComplex.tensorObj C C)

/-- `(α ∪ β)(z) = α(x)·β(y)` when the `(p, q)`-component of `D z` is `x ⊗ y` (no sign). -/
theorem cellularCup_apply_of_tmul {p q n : ℤ} (h : p + q = n) (α : C.X p →ₗ[R] R)
    (β : C.X q →ₗ[R] R) (z : C.X n) (x : C.X p) (y : C.X q)
    (hz : (C.tensorObjProj C p q n h).hom ((D.f n).hom z) = x ⊗ₜ y) :
    C.cellularCup D h α β z = α x * β y := by
  simp only [cellularCup, LinearMap.compr₂_apply, TensorProduct.mapBilinear_apply,
    LinearMap.comp_apply, LinearMap.lcomp_apply, hz]
  show LinearMap.mul' R R (TensorProduct.map α β (x ⊗ₜ y)) = _
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- Unit law: if the `(0, n)`-component of `D z` is `e ⊗ z` with `ε(e) = 1`, then
`(ε ∪ β)(z) = β(z)`. -/
theorem cellularCup_counit {n : ℤ} (h : 0 + n = n) (ε : C.X 0 →ₗ[R] R) (β : C.X n →ₗ[R] R)
    (z : C.X n) (e : C.X 0) (he : ε e = 1)
    (hz : (C.tensorObjProj C 0 n n h).hom ((D.f n).hom z) = e ⊗ₜ z) :
    C.cellularCup D h ε β z = β z := by
  rw [cellularCup_apply_of_tmul C D h ε β z e z hz, he, one_mul]

/-- Degenerate case: the zero diagonal `D = 0` gives the zero cup product, `α ∪ β = 0`. -/
theorem cellularCup_zero {p q n : ℤ} (h : p + q = n) (α : C.X p →ₗ[R] R)
    (β : C.X q →ₗ[R] R) : C.cellularCup 0 h α β = 0 := by
  ext z
  simp [cellularCup]

end ChainComplex
