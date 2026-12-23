/-
The complex `ℤ[t, t⁻¹] ⊗ C_*(E)` of a regular covering and the homology of its infinite cyclic
quotient.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Covering.QuotientByKernel
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.CWComplex.FilteredMap
import Canon.Lemmas.EulerStructure.FundamentalFamilyLift
import Canon.Lemmas.SingularHomology.Basic

/-!
# The homology of `ℤ[t, t⁻¹] ⊗ C_*(E)` is the homology of an infinite cyclic covering

Let `p : E → X` be a quotient covering map, with group `G`, of a finite CW complex, and let `ψ`
be a homomorphism from `G` onto the infinite cyclic group.  The cellular chain complex `C_*(E)`
is a complex of free modules over `ℤ[G]`, and `ψ` induces a ring homomorphism from `ℤ[G]` to
the ring `ℤ[t, t⁻¹]` of Laurent polynomials.  The complex `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` is the
cellular chain complex of the quotient `E'` of `E` by the kernel of `ψ`, an infinite cyclic
covering of `X`, so its homology is the singular homology of `E'`, and multiplication by `t`
is the map induced by a generating covering transformation.

## Main results

* `AlgebraicTopology.exists_addEquiv_homology_of_addEquiv`: isomorphisms of abelian groups
  between the terms of two chain complexes of modules, possibly over different rings, that
  commute with the differentials induce isomorphisms on homology.
* `ExtendScalars.exists_addEquiv_of_basis`: the extension of scalars of a free module along a
  semilinear map that carries a basis to a basis.
* `Topology.RelCWComplex.exists_addEquiv_extendScalars_cellularChainComplex`: the complex
  `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` is the cellular chain complex of a quotient `Y` of `E` on which the
  infinite cyclic group acts compatibly with `ψ`.
* `Topology.CWComplex.exists_addEquiv_homology_of_cyclicQuotient`: the homology of
  `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` is that of the singular chains of such a quotient.
* `Topology.CWComplex.exists_cyclicCovering_singularChain_homology_addEquiv`: the same with the
  singular chains of the covering, in any universe.
* `Topology.CWComplex.exists_cyclicCovering_homology_addEquiv`: the homology of
  `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` is the singular homology of an infinite cyclic covering of `X`, with
  `t` acting by the covering transformation `y ↦ 1 +ᵥ y`.
-/

open CategoryTheory Set Metric AlgebraicTopology
open LaurentPolynomial

universe u v w u' v'

namespace AlgebraicTopology


variable {R : Type v} [CommRing R] {R' : Type v'} [CommRing R']
  {K : ChainComplex (ModuleCat.{max u v} R) ℕ} {K' : ChainComplex (ModuleCat.{max u' v'} R') ℕ}

/-- Additive bijections of the chain groups that commute with the differentials preserve
cycles. -/
private theorem isCycle_addEquiv_iff (f : ∀ i, K.X i ≃+ K'.X i)
    (hf : ∀ i (x : K.X (i + 1)),
      f i ((K.d (i + 1) i).hom x) = (K'.d (i + 1) i).hom (f (i + 1) x)) (n : ℕ) (x : K.X n) :
    IsCycle R' K' n (f n x) ↔ IsCycle R K n x := by
  cases n with
  | zero => exact ⟨fun _ => isCycle_zero R x, fun _ => isCycle_zero R' _⟩
  | succ m =>
    rw [isCycle_succ_iff, isCycle_succ_iff, ← hf m x]
    exact (f m).map_eq_zero_iff

/-- The map on homology classes induced by additive bijections of the chain groups that commute
with the differentials. -/
private theorem exists_addMonoidHom_homology (f : ∀ i, K.X i ≃+ K'.X i)
    (hf : ∀ i (x : K.X (i + 1)),
      f i ((K.d (i + 1) i).hom x) = (K'.d (i + 1) i).hom (f (i + 1) x)) (n : ℕ) :
    ∃ Φ : K.homology n →+ K'.homology n, ∀ x, IsCycle R K n x →
      Φ (cycleClass R K n x) = cycleClass R' K' n (f n x) := by
  have hex : ∀ z : K.homology n, ∃ x, IsCycle R K n x ∧ cycleClass R K n x = z :=
    exists_cycleClass R n
  choose s hs hs' using hex
  have key : ∀ x, IsCycle R K n x →
      cycleClass R' K' n (f n (s (cycleClass R K n x))) = cycleClass R' K' n (f n x) := by
    intro x hx
    have h1 := hs (cycleClass R K n x)
    obtain ⟨w, hw⟩ := (cycleClass_eq_cycleClass_iff R n _ _ h1 hx).1 (hs' (cycleClass R K n x))
    refine (cycleClass_eq_cycleClass_iff R' n _ _ ((isCycle_addEquiv_iff f hf n _).2 h1)
      ((isCycle_addEquiv_iff f hf n _).2 hx)).2 ⟨f (n + 1) w, ?_⟩
    rw [← hf, hw, map_sub]
  refine ⟨AddMonoidHom.mk' (fun z => cycleClass R' K' n (f n (s z))) fun z z' => ?_, key⟩
  have h1 := hs z
  have h2 := hs z'
  have h3 : cycleClass R K n (s z + s z') = z + z' := by
    rw [cycleClass_add R n _ _ h1 h2, hs', hs']
  have h4 := key (s z + s z') (h1.add R n h2)
  rw [h3] at h4
  rw [h4, map_add, cycleClass_add R' n _ _ ((isCycle_addEquiv_iff f hf n _).2 h1)
    ((isCycle_addEquiv_iff f hf n _).2 h2)]

/-- **Additive bijections of chain groups induce bijections on homology.**  Let `K` and `K'` be
chain complexes of modules, possibly over different rings, and let `f i : K_i ≃ K'_i` be
isomorphisms of abelian groups that commute with the differentials.  Then the homology groups of
`K` and `K'` are isomorphic, the class of a cycle `x` corresponding to the class of `f x`. -/
theorem exists_addEquiv_homology_of_addEquiv (f : ∀ i, K.X i ≃+ K'.X i)
    (hf : ∀ i (x : K.X (i + 1)),
      f i ((K.d (i + 1) i).hom x) = (K'.d (i + 1) i).hom (f (i + 1) x)) (n : ℕ) :
    ∃ Φ : K.homology n ≃+ K'.homology n, ∀ x, IsCycle R K n x →
      Φ (cycleClass R K n x) = cycleClass R' K' n (f n x) := by
  obtain ⟨Φ, hΦ⟩ := exists_addMonoidHom_homology f hf n
  have hf' : ∀ i (y : K'.X (i + 1)),
      (f i).symm ((K'.d (i + 1) i).hom y) = (K.d (i + 1) i).hom ((f (i + 1)).symm y) := by
    intro i y
    rw [AddEquiv.symm_apply_eq, hf, AddEquiv.apply_symm_apply]
  obtain ⟨Ψ, hΨ⟩ := exists_addMonoidHom_homology (fun i => (f i).symm) hf' n
  refine ⟨AddEquiv.mk' ⟨Φ, Ψ, fun z => ?_, fun z => ?_⟩ Φ.map_add, hΦ⟩
  · obtain ⟨x, hx, rfl⟩ := exists_cycleClass R n z
    rw [hΦ x hx, hΨ _ ((isCycle_addEquiv_iff f hf n x).2 hx), AddEquiv.symm_apply_apply]
  · obtain ⟨y, hy, rfl⟩ := exists_cycleClass R' n z
    have hy' : IsCycle R K n ((f n).symm y) := by
      rw [← isCycle_addEquiv_iff f hf n, AddEquiv.apply_symm_apply]
      exact hy
    rw [hΨ y hy, hΦ _ hy', AddEquiv.apply_symm_apply]

end AlgebraicTopology

namespace ExtendScalars


/-- **Extension of scalars of a free module along a semilinear map of bases.**  Let `b` be a
basis of the module `M` over a ring `S`, let `φ : S → Λ` be a ring homomorphism to a commutative
ring and `e : Λ ≃ S'` an isomorphism of rings.  An additive map `ρ` from `M` to a module `N`
over `S'` that is semilinear along `e ∘ φ` and carries `b` to a basis of `N` induces an
isomorphism of abelian groups `Λ ⊗_φ M ≃ N`, with `1 ⊗ m ↦ ρ m`, semilinear along `e`. -/
theorem exists_addEquiv_of_basis {S : Type w} [Ring S] {Λ : Type u} [CommRing Λ] (φ : S →+* Λ)
    {S' : Type*} [Ring S'] (e : Λ ≃+* S') {M : Type v} [AddCommGroup M] [Module S M]
    {N : Type*} [AddCommGroup N] [Module S' N] {ι : Type*} (b : Module.Basis ι S M)
    (b' : Module.Basis ι S' N) (ρ : M →+ N) (hρ : ∀ (s : S) (m : M), ρ (s • m) = e (φ s) • ρ m)
    (hb : ∀ i, ρ (b i) = b' i) :
    ∃ F : ExtendScalars φ M ≃+ N,
      (∀ m, F (mk φ m) = ρ m) ∧ ∀ (a : Λ) (x : ExtendScalars φ M), F (a • x) = e a • F x := by
  let _ : Module Λ N := Module.compHom N (e : Λ →+* S')
  have hsmul : ∀ (a : Λ) (y : N), a • y = e a • y := fun _ _ => rfl
  let L : ExtendScalars φ M →ₗ[Λ] N := lift φ ρ fun s m => (hρ s m).trans (hsmul _ _).symm
  let b₁ : Module.Basis ι Λ (ExtendScalars φ M) := basis φ b
  let b₂ : Module.Basis ι Λ N := b'.mapCoeffs e.symm fun c x => by
    rw [hsmul, e.apply_symm_apply]
  let Eq : ExtendScalars φ M ≃ₗ[Λ] N := b₁.equiv b₂ (Equiv.refl ι)
  have hL : L = Eq.toLinearMap := b₁.ext fun i => by
    have h1 : L (b₁ i) = b' i := by
      change L (basis φ b i) = b' i
      rw [basis_apply, lift_mk, hb]
    have h2 : Eq (b₁ i) = b' i := by
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mapCoeffs_apply]
    exact h1.trans h2.symm
  refine ⟨Eq.toAddEquiv, fun m => ?_, fun a x => ?_⟩
  · change Eq.toLinearMap (mk φ m) = ρ m
    rw [← hL, lift_mk]
  · change Eq (a • x) = e a • Eq x
    rw [map_smul, hsmul]

end ExtendScalars

namespace Topology.RelCWComplex


section Semilinear

variable {E Y X : Type u} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
  [T2Space X] {p : E → X} {q : Y → X} (C : Set X) {D : Set X} [RelCWComplex C D]
  {G : Type w} {H : Type v} [Group G] [MulAction G E] [ContinuousConstSMul G E] [Group H] [MulAction H Y]
  [ContinuousConstSMul H Y]

omit [TopologicalSpace E] [TopologicalSpace Y] in
/-- A map over the base carries the preimages of the skeleta into the preimages of the
skeleta. -/
private theorem mapsTo_liftedSkeletonLT_of_over {r : E → Y} (hqr : ∀ e, q (r e) = p e) (n : ℕ) :
    MapsTo r (liftedSkeletonLT p C n) (liftedSkeletonLT q C n) := by
  intro e he
  unfold liftedSkeletonLT at he ⊢
  rw [mem_preimage, hqr]
  exact he

/-- The map induced on cellular chains by a map over the base that is equivariant along a
homomorphism `k` of the groups intertwines the action of `g` with the action of `k g`. -/
private theorem deckMap_filteredChainMap_of_equivariant (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hq : ∀ (h : H) (y : Y), q (h • y) = q y) (k : G →* H) (r : C(E, Y))
    (hqr : ∀ e, q (r e) = p e) (hr : ∀ (g : G) (e : E), r (g • e) = k g • r e) (n : ℕ) (g : G) :
    deckMap ℤ C G hp n g ≫
        filteredChainMap ℤ p q C C r (mapsTo_liftedSkeletonLT_of_over C hqr) n =
      filteredChainMap ℤ p q C C r (mapsTo_liftedSkeletonLT_of_over C hqr) n ≫
        deckMap ℤ C H hq n (k g) := by
  have h1 : r.comp (smulMap G g) = (smulMap H (k g)).comp r := ContinuousMap.ext fun e => hr g e
  exact ((relativeHomology.map_comp ℤ (smulMap G g) r _ _ _ _ _ _ _ n).symm.trans
    (relativeHomology.map_congr ℤ h1 _ _ _ _ _ _ n)).trans
    (relativeHomology.map_comp ℤ r (smulMap H (k g)) _ _ _ _ _ _ _ n)

/-- The map induced on the equivariant cellular chains by a map over the base that is
equivariant along a homomorphism `k` of the groups, as an additive map. -/
private noncomputable def semilinearChainMap (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hq : ∀ (h : H) (y : Y), q (h • y) = q y) (r : C(E, Y)) (hqr : ∀ e, q (r e) = p e) (n : ℕ) :
    (equivariantCellularComplex ℤ C G hp).X n →+
      (equivariantCellularComplex ℤ C H hq).X n where
  toFun x := (filteredChainMap ℤ p q C C r (mapsTo_liftedSkeletonLT_of_over C hqr) n).hom x
  map_zero' := map_zero _
  map_add' x y := map_add _ x y

/-- The induced map is semilinear on group elements. -/
private theorem semilinearChainMap_of_smul (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hq : ∀ (h : H) (y : Y), q (h • y) = q y) (k : G →* H) (r : C(E, Y))
    (hqr : ∀ e, q (r e) = p e) (hr : ∀ (g : G) (e : E), r (g • e) = k g • r e) (n : ℕ) (g : G)
    (m : (equivariantCellularComplex ℤ C G hp).X n) :
    semilinearChainMap C hp hq r hqr n (MonoidAlgebra.of ℤ G g • m) =
      MonoidAlgebra.of ℤ H (k g) • semilinearChainMap C hp hq r hqr n m := by
  have h1 : (MonoidAlgebra.of ℤ G g • m : (deckRepresentation ℤ C G hp n).asModule) =
      (deckMap ℤ C G hp n g).hom m :=
    ((deckRepresentation ℤ C G hp n).asModuleEquiv_symm_map_rho g m).symm
  have h2 : (MonoidAlgebra.of ℤ H (k g) • semilinearChainMap C hp hq r hqr n m :
      (deckRepresentation ℤ C H hq n).asModule) =
      (deckMap ℤ C H hq n (k g)).hom (semilinearChainMap C hp hq r hqr n m) :=
    ((deckRepresentation ℤ C H hq n).asModuleEquiv_symm_map_rho (k g) _).symm
  refine (congrArg (semilinearChainMap C hp hq r hqr n) h1).trans (Eq.trans ?_ h2.symm)
  exact congrArg (fun φ => φ.hom m)
    (deckMap_filteredChainMap_of_equivariant C hp hq k r hqr hr n g)

end Semilinear

section Laurent

variable {E Y X : Type u} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
  [T2Space X] {p : E → X} {q : Y → X} (C : Set X) {D : Set X} [RelCWComplex C D]
  {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E]
  [MulAction (Multiplicative ℤ) Y] [ContinuousConstSMul (Multiplicative ℤ) Y]

/-- The isomorphism of `ℤ[t, t⁻¹]` with the group ring of the infinite cyclic group sends the
image of a group element `g` under `ℤ[G] → ℤ[t, t⁻¹]` to the group element `ψ g`. -/
private theorem toMultiplicative_groupRingHom_of (ψ : G →* Multiplicative ℤ) (g : G) :
    AddMonoidAlgebra.toMultiplicative ℤ ℤ (Alexander.groupRingHom ψ (MonoidAlgebra.of ℤ G g)) =
      MonoidAlgebra.of ℤ (Multiplicative ℤ) (ψ g) := by
  rw [Alexander.groupRingHom_of]
  exact AddMonoidAlgebra.toMultiplicative_single _ _

/-- The induced map is semilinear along `ℤ[G] → ℤ[t, t⁻¹] ≃ ℤ[ℤ]`. -/
private theorem semilinearChainMap_smul (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hq : ∀ (h : Multiplicative ℤ) (y : Y), q (h • y) = q y) (ψ : G →* Multiplicative ℤ)
    (r : C(E, Y)) (hqr : ∀ e, q (r e) = p e) (hr : ∀ (g : G) (e : E), r (g • e) = ψ g • r e)
    (n : ℕ) (s : MonoidAlgebra ℤ G) (m : (equivariantCellularComplex ℤ C G hp).X n) :
    semilinearChainMap C hp hq r hqr n (s • m) =
      AddMonoidAlgebra.toMultiplicative ℤ ℤ (Alexander.groupRingHom ψ s) •
        semilinearChainMap C hp hq r hqr n m := by
  induction s using MonoidAlgebra.induction_on with
  | of g =>
    rw [toMultiplicative_groupRingHom_of]
    exact semilinearChainMap_of_smul C hp hq ψ r hqr hr n g m
  | add x y hx hy =>
    rw [add_smul, map_add, hx, hy, map_add, map_add, add_smul]
  | smul z x hx =>
    rw [smul_assoc, map_zsmul, hx, map_zsmul, map_zsmul, smul_assoc]

end Laurent

section Covering

variable {E Y X : Type u} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] {p : E → X} {q : Y → X}
  {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E]
  [MulAction (Multiplicative ℤ) Y] [ContinuousConstSMul (Multiplicative ℤ) Y]

/-- In every degree, `ℤ[t, t⁻¹] ⊗_ψ C_n(E)` is the group of cellular chains of the quotient
`Y`, the isomorphism being induced by the quotient map and semilinear along
`ℤ[t, t⁻¹] ≃ ℤ[ℤ]`. -/
private theorem exists_addEquiv_extendScalars_X (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q (Multiplicative ℤ)) (ψ : G →* Multiplicative ℤ) (r : C(E, Y))
    (hqr : ∀ e, q (r e) = p e) (hr : ∀ (g : G) (e : E), r (g • e) = ψ g • r e)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) :
    ∃ F : ExtendScalars (Alexander.groupRingHom ψ)
          ((equivariantCellularComplex ℤ (univ : Set X) G fun g _ => hp.map_smul g).X n) ≃+
        (equivariantCellularComplex ℤ (univ : Set X) (Multiplicative ℤ)
          fun h _ => hq.map_smul h).X n,
      (∀ m, F (ExtendScalars.mk _ m) =
        semilinearChainMap (univ : Set X) (fun g _ => hp.map_smul g) (fun h _ => hq.map_smul h)
          r hqr n m) ∧
        ∀ (a : ℤ[T;T⁻¹]) x, F (a • x) = AddMonoidAlgebra.toMultiplicative ℤ ℤ a • F x := by
  let f' : Topology.CWComplex.FundamentalFamily q :=
    .mk hq.isCoveringMap (fun n i => r.comp (f.lift n i)) fun n i v => by
      rw [ContinuousMap.comp_apply, hqr, f.apply_lift]
  obtain ⟨B, hB⟩ := exists_basis_equivariantCellularComplex ℤ hp f n
  obtain ⟨B', hB'⟩ := exists_basis_equivariantCellularComplex ℤ hq f' n
  refine ExtendScalars.exists_addEquiv_of_basis _ _ B B' _
    (semilinearChainMap_smul (univ : Set X) _ _ ψ r hqr hr n) fun i => ?_
  rw [hB, hB']
  refine filteredChainMap_cellClass ℤ p q (univ : Set X) (univ : Set X) r _ n (f.lift n i)
    (fun x => ?_) (fun x hx => ?_)
  · unfold liftedSkeletonLT
    rw [mem_preimage, Nat.cast_add_one, f.apply_lift]
    exact closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩
  · unfold liftedSkeletonLT
    rw [mem_preimage, f.apply_lift]
    exact (map_mem_skeletonLT_iff i x.2).2 (mem_sphere_zero_iff_norm.2 hx)

/-- **The complex `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` is the cellular chain complex of an infinite cyclic
quotient.**  Let `p : E → X` and `q : Y → X` be quotient covering maps of a CW complex, with
groups `G` and the infinite cyclic group, and let `r : E → Y` be a map over `X` that is
equivariant along a homomorphism `ψ` from `G` to the infinite cyclic group.  Then there are
isomorphisms of abelian groups between the terms of `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` and the groups of
cellular chains of `Y` that commute with the differentials and carry multiplication by `t` to
the map induced by the generator of the infinite cyclic group acting on `Y`. -/
theorem exists_addEquiv_extendScalars_cellularChainComplex (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q (Multiplicative ℤ)) (ψ : G →* Multiplicative ℤ) (r : C(E, Y))
    (hqr : ∀ e, q (r e) = p e) (hr : ∀ (g : G) (e : E), r (g • e) = ψ g • r e)
    (f : Topology.CWComplex.FundamentalFamily p) :
    ∃ F : ∀ n, (ExtendScalars.complex (Alexander.groupRingHom ψ)
          (equivariantCellularComplex ℤ (univ : Set X) G fun g _ => hp.map_smul g)).X n ≃+
        (cellularChainComplexB ℤ q (univ : Set X)).X n,
      (∀ n x, F n (((ExtendScalars.complex (Alexander.groupRingHom ψ)
          (equivariantCellularComplex ℤ (univ : Set X) G fun g _ => hp.map_smul g)).d
            (n + 1) n).hom x) =
        ((cellularChainComplexB ℤ q (univ : Set X)).d (n + 1) n).hom (F (n + 1) x)) ∧
      ∀ n x, F n ((T 1 : ℤ[T;T⁻¹]) • x) =
        (deckMap ℤ (univ : Set X) (Multiplicative ℤ) (fun h _ => hq.map_smul h) n
          (Multiplicative.ofAdd 1)).hom (F n x) := by
  choose F hF1 hF2 using fun n => exists_addEquiv_extendScalars_X hp hq ψ r hqr hr f n
  refine ⟨F, fun n x => ?_, fun n x => ?_⟩
  · have hd : ∀ m : (equivariantCellularComplex ℤ (univ : Set X) G
          fun g _ => hp.map_smul g).X (n + 1),
        semilinearChainMap (univ : Set X) (fun g _ => hp.map_smul g) (fun h _ => hq.map_smul h)
            r hqr n (((equivariantCellularComplex ℤ (univ : Set X) G
              fun g _ => hp.map_smul g).d (n + 1) n).hom m) =
          ((equivariantCellularComplex ℤ (univ : Set X) (Multiplicative ℤ)
              fun h _ => hq.map_smul h).d (n + 1) n).hom
            (semilinearChainMap (univ : Set X) (fun g _ => hp.map_smul g)
              (fun h _ => hq.map_smul h) r hqr (n + 1) m) := by
      intro m
      refine (congrArg (semilinearChainMap (univ : Set X) (fun g _ => hp.map_smul g)
        (fun h _ => hq.map_smul h) r hqr n)
        (equivariantCellularComplex_d_hom_apply ℤ (univ : Set X) G _ n m)).trans ?_
      refine Eq.trans ?_ (equivariantCellularComplex_d_hom_apply ℤ (univ : Set X)
        (Multiplicative ℤ) _ n _).symm
      exact congrArg (fun φ => φ.hom m)
        (cellularDifferential_filteredChainMap ℤ p q (univ : Set X) (univ : Set X) r _ n)
    have key : ∀ x : ExtendScalars (Alexander.groupRingHom ψ)
          ((equivariantCellularComplex ℤ (univ : Set X) G fun g _ => hp.map_smul g).X
            (n + 1)),
        F n (ExtendScalars.map (Alexander.groupRingHom ψ)
            ((equivariantCellularComplex ℤ (univ : Set X) G
              fun g _ => hp.map_smul g).d (n + 1) n).hom x) =
          ((equivariantCellularComplex ℤ (univ : Set X) (Multiplicative ℤ)
            fun h _ => hq.map_smul h).d (n + 1) n).hom (F (n + 1) x) := by
      intro x
      induction x using ExtendScalars.induction_on (Alexander.groupRingHom ψ) with
      | h0 => rw [map_zero, map_zero, map_zero, map_zero]
      | hmk a m =>
        rw [map_smul, ExtendScalars.map_mk, hF2, hF1, hF2, hF1, hd, map_smul]
      | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    refine (key x).trans ?_
    refine (equivariantCellularComplex_d_hom_apply ℤ (univ : Set X)
      (Multiplicative ℤ) _ n _).trans ?_
    exact congrArg (fun φ => φ.hom (F (n + 1) x))
      (cellularChainComplex_dB ℤ q (univ : Set X) n).symm
  · have h1 : AddMonoidAlgebra.toMultiplicative ℤ ℤ (T 1 : ℤ[T;T⁻¹]) =
        MonoidAlgebra.of ℤ (Multiplicative ℤ) (Multiplicative.ofAdd 1) :=
      AddMonoidAlgebra.toMultiplicative_single _ _
    refine (hF2 n (T 1) x).trans ?_
    rw [h1]
    exact ((deckRepresentation ℤ (univ : Set X) (Multiplicative ℤ)
      (fun h _ => hq.map_smul h) n).asModuleEquiv_symm_map_rho (Multiplicative.ofAdd 1) _).symm

end Covering

end Topology.RelCWComplex

/-- A quotient covering map for an action of the infinite cyclic group, written additively. -/
theorem IsQuotientCoveringMap.toAdditive_int {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] [MulAction (Multiplicative ℤ) Y] {q : Y → X}
    (hq : IsQuotientCoveringMap q (Multiplicative ℤ)) :
    letI : AddAction ℤ Y :=
      { vadd := fun n y => Multiplicative.ofAdd n • y
        zero_vadd := fun y => one_smul (Multiplicative ℤ) y
        add_vadd := fun m n y => mul_smul (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) y }
    IsAddQuotientCoveringMap q ℤ :=
  letI : AddAction ℤ Y :=
    { vadd := fun n y => Multiplicative.ofAdd n • y
      zero_vadd := fun y => one_smul (Multiplicative ℤ) y
      add_vadd := fun m n y => mul_smul (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) y }
  { toIsQuotientMap := hq.toIsQuotientMap
    continuous_const_vadd := fun n => hq.continuous_const_smul (Multiplicative.ofAdd n)
    apply_eq_iff_mem_orbit := fun {y₁ y₂} => hq.apply_eq_iff_mem_orbit.trans
      ⟨fun ⟨h, hh⟩ => ⟨Multiplicative.toAdd h, hh⟩, fun ⟨n, hn⟩ => ⟨Multiplicative.ofAdd n, hn⟩⟩
    disjoint := fun y => by
      obtain ⟨U, hU, hU'⟩ := hq.disjoint y
      exact ⟨U, hU, fun n hn =>
        Multiplicative.ofAdd.injective (hU' (Multiplicative.ofAdd n) hn)⟩ }

namespace Topology.CWComplex

open Topology.RelCWComplex

section SingularChain

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)]
  {p : E → X} {G : Type w} [Group G] [MulAction G E]

/-- **The homology of `ℤ[t, t⁻¹] ⊗ C_*(E)` is the homology of the singular chains of a given
cyclic quotient.**  Let `p : E → X` and `q : Y → X` be quotient covering maps of a finite CW
complex, with group `G` and the infinite cyclic group, and `r : E → Y` a map over `X` that is
equivariant along `ψ`.  In every degree the homology of `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` is isomorphic to
that of the singular chains of `Y`, multiplication by `t` being the map induced by the generator
of the infinite cyclic group. -/
theorem exists_addEquiv_homology_of_cyclicQuotient {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative ℤ) Y] {q : Y → X} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q (Multiplicative ℤ)) (ψ : G →* Multiplicative ℤ) (r : C(E, Y))
    (hqr : ∀ e, q (r e) = p e) (hr : ∀ (g : G) (e : E), r (g • e) = ψ g • r e) (i : ℕ) :
    haveI := hp.toContinuousConstSMul
    haveI := hq.toContinuousConstSMul
    ∃ Φ : (ExtendScalars.complex (Alexander.groupRingHom ψ)
          (equivariantCellularComplex ℤ (Set.univ : Set X) G
            fun g _ => hp.map_smul g)).homology i ≃+
        (singularChainComplexB ℤ Y).homology i,
      ∀ x, Φ ((T 1 : ℤ[T;T⁻¹]) • x) =
        (HomologicalComplex.homologyMap (singularChainMap ℤ
          (smulMap (Multiplicative ℤ) (Multiplicative.ofAdd 1))) i).hom (Φ x) := by
  have := hp.toContinuousConstSMul
  have := hq.toContinuousConstSMul
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  let f' : FundamentalFamily q :=
    .mk hq.isCoveringMap (fun n i => r.comp (f.lift n i)) fun n i v => by
      rw [ContinuousMap.comp_apply, hqr, f.apply_lift]
  obtain ⟨F, hFd, hFT⟩ := exists_addEquiv_extendScalars_cellularChainComplex hp hq ψ r hqr hr f
  obtain ⟨Φ₁, hΦ₁⟩ := exists_addEquiv_homology_of_addEquiv F hFd i
  obtain ⟨Φ₂, hΦ₂⟩ := exists_linearEquiv_isCellularRepresentative ℤ hq f' i
  let δ : C(Y, Y) := smulMap (Multiplicative ℤ) (Multiplicative.ofAdd 1)
  have hδ : ∀ n, MapsTo δ (liftedSkeletonLT q (univ : Set X) n)
      (liftedSkeletonLT q (univ : Set X) n) := fun n =>
    mapsTo_smul_liftedSkeletonLT (univ : Set X) (Multiplicative ℤ) (fun h _ => hq.map_smul h)
      (Multiplicative.ofAdd 1) n
  have h1 : ∀ z, Φ₁ ((T 1 : ℤ[T;T⁻¹]) • z) =
      (HomologicalComplex.homologyMap
        (filteredChainComplexMap ℤ q q (univ : Set X) (univ : Set X) δ hδ) i).hom (Φ₁ z) := by
    intro z
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ[T;T⁻¹] i z
    rw [← cycleClass_smul _ i _ x hx, hΦ₁ _ (hx.smul _ i _), hΦ₁ x hx,
      homologyMap_cycleClass ℤ _ i _ ((isCycle_addEquiv_iff F hFd i x).2 hx)]
    congr 1
    exact hFT i x
  have h2 : ∀ a, Φ₂ ((HomologicalComplex.homologyMap
        (filteredChainComplexMap ℤ q q (univ : Set X) (univ : Set X) δ hδ) i).hom a) =
      (HomologicalComplex.homologyMap (singularChainMap ℤ δ) i).hom (Φ₂ a) := fun a =>
    (hΦ₂ _ _).1 (IsCellularRepresentative.homologyMap_filtered ℤ δ hδ ((hΦ₂ a _).2 rfl))
  refine ⟨Φ₁.trans Φ₂.toAddEquiv, fun x => ?_⟩
  change Φ₂ (Φ₁ ((T 1 : ℤ[T;T⁻¹]) • x)) = _
  rw [h1, h2]
  rfl

/-- **The homology of `ℤ[t, t⁻¹] ⊗ C_*(E)` is the homology of the singular chains of an infinite
cyclic covering**, in any universe.  Let `p : E → X` be a quotient covering map, with group `G`,
of a finite CW complex from a path connected space, and `ψ` a homomorphism from `G` onto the
infinite cyclic group.  There is a quotient covering map `p' : E' → X` for an action of the
integers on a path connected space `E'` such that, in every degree, the homology of
`ℤ[t, t⁻¹] ⊗_ψ C_*(E)` is isomorphic to that of the singular chains of `E'`, multiplication by
`t` being the map induced by the covering transformation `y ↦ 1 +ᵥ y`. -/
theorem exists_cyclicCovering_singularChain_homology_addEquiv [PathConnectedSpace E]
    (hp : IsQuotientCoveringMap p G) (ψ : G →* Multiplicative ℤ) (hψ : Function.Surjective ψ) :
    haveI := hp.toContinuousConstSMul
    ∃ (E' : Type u) (_ : TopologicalSpace E') (_ : AddAction ℤ E') (p' : E' → X)
      (hp' : IsAddQuotientCoveringMap p' ℤ), PathConnectedSpace E' ∧
      ∀ i : ℕ, ∃ Φ : (ExtendScalars.complex (Alexander.groupRingHom ψ)
            (equivariantCellularComplex ℤ (Set.univ : Set X) G
              fun g _ => hp.map_smul g)).homology i ≃+
          (singularChainComplexB ℤ E').homology i,
        ∀ x, Φ ((T 1 : ℤ[T;T⁻¹]) • x) =
          (HomologicalComplex.homologyMap (singularChainMap ℤ
            ⟨fun y : E' => (1 : ℤ) +ᵥ y, hp'.continuous_const_vadd 1⟩) i).hom (Φ x) := by
  have := hp.toContinuousConstSMul
  obtain ⟨Y, tY, aY, r, q, hq, hqr, hr, hrsurj⟩ := hp.exists_quotient_of_surjective ψ hψ
  have := hq.toContinuousConstSMul
  let addY : AddAction ℤ Y :=
    { vadd := fun n y => Multiplicative.ofAdd n • y
      zero_vadd := fun y => one_smul (Multiplicative ℤ) y
      add_vadd := fun m n y => mul_smul (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) y }
  have hq' : IsAddQuotientCoveringMap q ℤ := hq.toAdditive_int
  have hpc : PathConnectedSpace Y := hrsurj.pathConnectedSpace r.continuous
  refine ⟨Y, tY, addY, q, hq', hpc, fun i => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_homology_of_cyclicQuotient hp hq ψ r hqr hr i
  exact ⟨Φ, hΦ⟩

end SingularChain

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)]
  {p : E → X} {G : Type} [Group G] [MulAction G E]

/-- **The homology of `ℤ[t, t⁻¹] ⊗ C_*(E)` is the singular homology of a given cyclic quotient**,
with integer coefficients, multiplication by `t` being the map induced by the generator. -/
theorem exists_addEquiv_singularHomology_of_cyclicQuotient {Y : Type} [TopologicalSpace Y]
    [MulAction (Multiplicative ℤ) Y] {q : Y → X} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q (Multiplicative ℤ)) (ψ : G →* Multiplicative ℤ) (r : C(E, Y))
    (hqr : ∀ e, q (r e) = p e) (hr : ∀ (g : G) (e : E), r (g • e) = ψ g • r e) (i : ℕ) :
    haveI := hp.toContinuousConstSMul
    haveI := hq.toContinuousConstSMul
    ∃ Φ : (ExtendScalars.complex (Alexander.groupRingHom ψ)
          (equivariantCellularComplex ℤ (Set.univ : Set X) G
            fun g _ => hp.map_smul g)).homology i ≃+
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) i).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)),
      ∀ x, Φ ((T 1 : ℤ[T;T⁻¹]) • x) =
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) i).obj
          (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom (smulMap (Multiplicative ℤ) (Multiplicative.ofAdd 1)))).hom (Φ x) := by
  have := hp.toContinuousConstSMul
  have := hq.toContinuousConstSMul
  obtain ⟨Φ, h1⟩ := exists_addEquiv_homology_of_cyclicQuotient hp hq ψ r hqr hr i
  let Φ₃ := singularHomologyLinearEquivOfCoefficients (R := ℤ)
    (A := ModuleCat.of ℤ (ULift.{0} ℤ)) (B := ModuleCat.of ℤ ℤ) ULift.moduleEquiv i Y
  let δ : C(Y, Y) := smulMap (Multiplicative ℤ) (Multiplicative.ofAdd 1)
  have h3 : ∀ ξ, Φ₃ ((HomologicalComplex.homologyMap (singularChainMap ℤ δ) i).hom ξ) =
      (((singularHomologyFunctor (ModuleCat ℤ) i).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom δ)).hom (Φ₃ ξ) := by
    intro ξ
    have h := ((singularHomologyFunctor (ModuleCat ℤ) i).map
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.hom).naturality (TopCat.ofHom δ)
    exact congrArg (fun φ => φ.hom ξ) h
  refine ⟨Φ.trans Φ₃.toAddEquiv, fun x => ?_⟩
  change Φ₃ (Φ ((T 1 : ℤ[T;T⁻¹]) • x)) = _
  rw [h1, h3]
  rfl

/-- **The homology of `ℤ[t, t⁻¹] ⊗ C_*(E)` is the singular homology of an infinite cyclic
covering.**  Let `p : E → X` be a quotient covering map, with group `G`, of a finite CW complex
from a path connected space, and `ψ` a homomorphism from `G` onto the infinite cyclic group.
There is a quotient covering map `p' : E' → X` for an action of the integers on a path connected
space `E'` such that, in every degree, the homology of the complex `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` is
isomorphic to the singular homology of `E'` with integer coefficients, multiplication by `t`
being the map induced by the covering transformation `y ↦ 1 +ᵥ y`. -/
theorem exists_cyclicCovering_homology_addEquiv [PathConnectedSpace E]
    (hp : IsQuotientCoveringMap p G) (ψ : G →* Multiplicative ℤ) (hψ : Function.Surjective ψ) :
    haveI := hp.toContinuousConstSMul
    ∃ (E' : Type) (_ : TopologicalSpace E') (_ : AddAction ℤ E') (p' : E' → X)
      (hp' : IsAddQuotientCoveringMap p' ℤ), PathConnectedSpace E' ∧
      ∀ i : ℕ, ∃ Φ : (ExtendScalars.complex (Alexander.groupRingHom ψ)
            (equivariantCellularComplex ℤ (Set.univ : Set X) G
              fun g _ => hp.map_smul g)).homology i ≃+
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) i).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.of E')),
        ∀ x, Φ ((T 1 : ℤ[T;T⁻¹]) • x) =
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) i).obj
            (ModuleCat.of ℤ ℤ)).map
              (TopCat.ofHom ⟨fun y : E' => (1 : ℤ) +ᵥ y, hp'.continuous_const_vadd 1⟩)).hom
            (Φ x) := by
  have := hp.toContinuousConstSMul
  obtain ⟨Y, tY, aY, r, q, hq, hqr, hr, hrsurj⟩ := hp.exists_quotient_of_surjective ψ hψ
  let addY : AddAction ℤ Y :=
    { vadd := fun n y => Multiplicative.ofAdd n • y
      zero_vadd := fun y => one_smul (Multiplicative ℤ) y
      add_vadd := fun m n y => mul_smul (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) y }
  refine ⟨Y, tY, addY, q, hq.toAdditive_int, hrsurj.pathConnectedSpace r.continuous, fun i => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_singularHomology_of_cyclicQuotient hp hq ψ r hqr hr i
  exact ⟨Φ, hΦ⟩

end Topology.CWComplex
