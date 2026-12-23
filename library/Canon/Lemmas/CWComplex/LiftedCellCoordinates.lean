/-
Coordinates of cellular chains of a covering at the cells of a fundamental family.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.FilteredMap

/-!
# Coordinates at the cells of a fundamental family

Let `p : E → X` be a regular covering of a CW complex with group `G` and `φ : ℤ[G] → F` a ring
homomorphism to a field.  The integral cellular chains of `E` are free on the translates of the
cells of a fundamental family, the complex `F ⊗_φ C_*(E)` has the basis of the signed cells of
the family, and the integral cellular chains of `X` have the basis of the signed cells of `X`.
For a chain of `E` that does not involve the translates `g • ẽ`, `g ≠ 1`, of a cell `ẽ` of the
family, the coordinate at `ẽ` upstairs is the image in `F` of the integral coordinate of its
projection to `X`.

## Main results

* `Module.Basis.addMonoidHom_apply_eq_zsmul`: an additive map that kills the basis vectors
  `(i, g)` with `i ≠ i₀` is computed by one coordinate on the elements without coordinates at
  `(i₀, g)`, `g ≠ g₀`.
* `Topology.CWComplex.FundamentalFamily.repr_mk_eq_intCast_repr`: the comparison of the
  coordinates.
-/

open CategoryTheory AlgebraicTopology Set

universe u v w

/-- An additive map `A` on a free abelian group with a basis indexed by pairs `(i, g)`, which
vanishes on the basis vectors `(i, g)` with `i ≠ i₀`, sends an element `x` whose coordinates at
the indices `(i₀, g)`, `g ≠ g₀`, vanish to the multiple of `A (b (i₀, g₀))` by the coordinate of
`x` at `(i₀, g₀)`. -/
theorem Module.Basis.addMonoidHom_apply_eq_zsmul {ι γ M V : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup V] (b : Module.Basis (ι × γ) ℤ M) (A : M →+ V) (i₀ : ι) (g₀ : γ)
    (hA : ∀ i g, i ≠ i₀ → A (b (i, g)) = 0) (x : M)
    (hx : ∀ g, g ≠ g₀ → b.repr x (i₀, g) = 0) :
    A x = b.repr x (i₀, g₀) • A (b (i₀, g₀)) := by
  classical
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  conv_lhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single (i₀, g₀)]
  · rw [map_zsmul]
  · rintro ⟨i, g⟩ _ hne
    rw [map_zsmul]
    by_cases hi : i = i₀
    · subst hi
      rw [hx g (fun hg => hne (by rw [hg])), zero_smul]
    · rw [hA i g hi, smul_zero]
  · intro hns
    rw [Finsupp.notMem_support_iff.1 hns, zero_smul, map_zero]

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : C(E, X)} {G : Type w} [Group G] [MulAction G E]
  [ContinuousConstSMul G E] {F : Type v} [Field F]

/-- **The coordinate of a lifted chain at a cell of the family.**  Let `p : E → X` be a regular
covering of a CW complex with group `G`, `f` a fundamental family of lifted cells, `o`
orientations and `ord` a numbering of the `n`-cells.  Let `x` be an integral cellular `n`-chain
of `E` whose coefficients at the translates `g • ẽ`, `g ≠ 1`, of the lifted cell `ẽ` number `l`
vanish.  Then the coordinate of `1 ⊗ x` in `F ⊗_φ C_n(E)` at the vector `1 ⊗ (± ẽ)`, with
respect to the basis of the signed cells of the family, is the image in `F` of the coordinate
of the projection of `x` to the cellular chains of `X` at the signed cell number `l`: both are
the sign of the cell times the coefficient of `x` at `ẽ`. -/
theorem FundamentalFamily.repr_mk_eq_intCast_repr (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (f : FundamentalFamily p) (o : ∀ n, cell (univ : Set X) n → ℤˣ)
    (n : ℕ) {N : ℕ} (ord : Fin N ≃ cell (univ : Set X) n)
    (b : Module.Basis (cell (univ : Set X) n × G) ℤ
      ((RelCWComplex.cellularChainComplexB ℤ p (univ : Set X)).X n))
    (hb : ∀ i g, b (i, g) = RelCWComplex.cellClass ℤ p (univ : Set X) n
      ((RelCWComplex.smulMap G g).comp (f.lift n i)))
    (c : Module.Basis (Fin N) F ((twistedCellularChainComplex hp φ).X n))
    (hc : ∀ l, c l = f.twistedCellClass hp φ o n (ord l))
    (d : Module.Basis (Fin N) ℤ
      ((RelCWComplex.cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n))
    (hd : ∀ l, d l = o n (ord l) •
      RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n (p.comp (f.lift n (ord l))))
    (x : (RelCWComplex.cellularChainComplexB ℤ p (univ : Set X)).X n) (l : Fin N)
    (hx : ∀ g : G, g ≠ 1 → b.repr x (ord l, g) = 0) :
    c.repr (ExtendScalars.mk φ ((RelCWComplex.deckRepresentation ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) n).asModuleEquiv.symm x)) l =
      ((d.repr ((RelCWComplex.filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p
        (fun _ _ h => h) n).hom x) l : ℤ) : F) := by
  classical
  -- the map `y ↦ 1 ⊗ y` and the projection to the base are additive
  let mkφ : (RelCWComplex.equivariantCellularComplex ℤ (univ : Set X) G
      fun g _ => hp.map_smul g).X n →+ (twistedCellularChainComplex hp φ).X n := ExtendScalars.mk φ
  let mkx : RelCWComplex.cellularChainGroup ℤ p (univ : Set X) n →
      (twistedCellularChainComplex hp φ).X n := fun y =>
    mkφ ((RelCWComplex.deckRepresentation ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) n).asModuleEquiv.symm y)
  have hmk0 : mkx 0 = 0 :=
    (congrArg mkφ (map_zero (RelCWComplex.deckRepresentation ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) n).asModuleEquiv.symm)).trans (map_zero mkφ)
  have hmkadd : ∀ y z, mkx (y + z) = mkx y + mkx z := fun y z =>
    (congrArg mkφ (map_add (RelCWComplex.deckRepresentation ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) n).asModuleEquiv.symm y z)).trans
      (map_add mkφ _ _)
  let P : RelCWComplex.cellularChainGroup ℤ p (univ : Set X) n →
      (RelCWComplex.cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n := fun y =>
    (RelCWComplex.filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p
      (fun _ _ h => h) n).hom y
  have hP0 : P 0 = 0 := map_zero (RelCWComplex.filteredChainMap ℤ p (id : X → X) (univ : Set X)
    (univ : Set X) p (fun _ _ h => h) n).hom
  have hPadd : ∀ y z, P (y + z) = P y + P z := fun y z =>
    map_add (RelCWComplex.filteredChainMap ℤ p (id : X → X) (univ : Set X)
      (univ : Set X) p (fun _ _ h => h) n).hom y z
  -- the coordinate upstairs, as an additive map
  let A₁ : RelCWComplex.cellularChainGroup ℤ p (univ : Set X) n →+ F :=
    { toFun := fun y => c.repr (mkx y) l
      map_zero' := by
        rw [hmk0, map_zero, Finsupp.zero_apply]
      map_add' := fun y z => by
        rw [hmkadd, map_add, Finsupp.add_apply] }
  -- the coordinate downstairs, as an additive map
  let A₂ : RelCWComplex.cellularChainGroup ℤ p (univ : Set X) n →+ ℤ :=
    { toFun := fun y => d.repr (P y) l
      map_zero' := by
        rw [hP0, map_zero, Finsupp.zero_apply]
      map_add' := fun y z => by
        rw [hPadd, map_add, Finsupp.add_apply] }
  -- the images of the basis vectors upstairs
  have hpG : ∀ (g : G) (e : E), p (g • e) = p e := fun g _ => hp.map_smul g
  have hmkb : ∀ i g, mkx (b (i, g)) =
      (φ (MonoidAlgebra.of ℤ G g) * ((o n i : ℤ) : F)) • c (ord.symm i) := by
    intro i g
    have h1 : mkx (b (i, g)) = mkφ (RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
        (fun g _ => hp.map_smul g) n ((RelCWComplex.smulMap G g).comp (f.lift n i))) :=
      congrArg mkx (hb i g)
    have h2 : mkφ (RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
        (fun g _ => hp.map_smul g) n ((RelCWComplex.smulMap G g).comp (f.lift n i))) =
        φ (MonoidAlgebra.of ℤ G g) • mkφ (RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
          (fun g _ => hp.map_smul g) n (f.lift n i)) :=
      (congrArg mkφ (RelCWComplex.of_smul_equivariantCellClass ℤ (univ : Set X) G
        (fun g _ => hp.map_smul g) n g (f.lift n i)).symm).trans
        (ExtendScalars.mk_smul φ _ _)
    have h3 : c (ord.symm i) = ((o n i : ℤ) : F) • mkφ (RelCWComplex.equivariantCellClass ℤ
        (univ : Set X) G (fun g _ => hp.map_smul g) n (f.lift n i)) := by
      rw [hc, Equiv.apply_symm_apply, Int.cast_smul_eq_zsmul]
      exact map_zsmul mkφ _ _
    rw [h1, h2, h3, smul_smul, mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
      mul_one]
  -- the images of the basis vectors downstairs
  have hPb : ∀ i g, P (b (i, g)) = o n i • d (ord.symm i) := by
    intro i g
    have h1 : P (b (i, g)) = RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n
        (p.comp ((RelCWComplex.smulMap G g).comp (f.lift n i))) :=
      (congrArg P (hb i g)).trans
        (RelCWComplex.filteredChainMap_cellClass ℤ p (id : X → X) (univ : Set X) (univ : Set X)
          p (fun _ _ h => h) n _
          (fun v => by
            change p (g • f.lift n i v) ∈ (RelCWComplex.skeletonLT (univ : Set X) _ : Set X)
            rw [hpG, f.apply_lift]
            exact RelCWComplex.closedCell_subset_skeletonLT n i ⟨v, v.2, rfl⟩)
          (fun v hv => by
            change p (g • f.lift n i v) ∈ (RelCWComplex.skeletonLT (univ : Set X) _ : Set X)
            rw [hpG, f.apply_lift]
            exact (RelCWComplex.map_mem_skeletonLT_iff i v.2).2 (mem_sphere_zero_iff_norm.2 hv)))
    have h2 : p.comp ((RelCWComplex.smulMap G g).comp (f.lift n i)) = p.comp (f.lift n i) :=
      ContinuousMap.ext fun v => hpG g _
    rw [h1, h2, hd, Equiv.apply_symm_apply, smul_smul, Int.units_mul_self, one_smul]
  -- both coordinates are the coordinate at the cell `ord l` itself, times its sign
  have hA₁ : ∀ i g, A₁ (b (i, g)) =
      φ (MonoidAlgebra.of ℤ G g) * ((o n i : ℤ) : F) * Finsupp.single (ord.symm i) (1 : F) l := by
    intro i g
    change c.repr (mkx (b (i, g))) l = _
    rw [hmkb, map_smul, Finsupp.smul_apply, c.repr_self, smul_eq_mul]
  have hA₂ : ∀ i g, A₂ (b (i, g)) =
      (o n i : ℤ) * Finsupp.single (ord.symm i) (1 : ℤ) l := by
    intro i g
    change d.repr (P (b (i, g))) l = _
    rw [hPb, Units.smul_def, map_zsmul, Finsupp.smul_apply, d.repr_self, smul_eq_mul]
  have hne : ∀ i, i ≠ ord l → ord.symm i ≠ l := fun i hi h => hi (by rw [← h, ord.apply_symm_apply])
  have hv₁ : A₁ (b (ord l, 1)) = ((o n (ord l) : ℤ) : F) := (hA₁ (ord l) 1).trans (by
    rw [ord.symm_apply_apply, Finsupp.single_eq_same, mul_one, MonoidAlgebra.of_apply,
      ← MonoidAlgebra.one_def, map_one, one_mul])
  have hv₂ : A₂ (b (ord l, 1)) = (o n (ord l) : ℤ) := (hA₂ (ord l) 1).trans (by
    rw [ord.symm_apply_apply, Finsupp.single_eq_same, mul_one])
  have h₁ : A₁ x = b.repr x (ord l, 1) • ((o n (ord l) : ℤ) : F) :=
    (Module.Basis.addMonoidHom_apply_eq_zsmul b A₁ (ord l) 1
      (fun i g hi => (hA₁ i g).trans (by rw [Finsupp.single_eq_of_ne (hne i hi).symm, mul_zero]))
      x hx).trans (congrArg (b.repr x (ord l, 1) • ·) hv₁)
  have h₂ : A₂ x = b.repr x (ord l, 1) • (o n (ord l) : ℤ) :=
    (Module.Basis.addMonoidHom_apply_eq_zsmul b A₂ (ord l) 1
      (fun i g hi => (hA₂ i g).trans (by rw [Finsupp.single_eq_of_ne (hne i hi).symm, mul_zero]))
      x hx).trans (congrArg (b.repr x (ord l, 1) • ·) hv₂)
  change A₁ x = ((A₂ x : ℤ) : F)
  rw [h₁, h₂, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]

end Topology.CWComplex
