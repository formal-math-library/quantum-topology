/-
The homogeneous parts of the homology of disoriented complexes, in the two parts of the library.
-/
import Canon.Algebra.GradedEulerChar
import Canon.Lemmas.ClarkMorrisonWalker.HomologyGrading
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.InducedMaps

/-!
# Homology parts of disoriented complexes in both forms

In `ClarkMorrisonWalker.homologyPart` the part of a bidegree consists of the classes, in the
homology of all chains, of the cycles of that degree; in `Canon.ClarkMorrisonWalker.KhHomology` it
is the cycles of that degree modulo the boundaries of chains of that degree.  An identification of
chains that respects degrees and differentials identifies the two, naturally in chain maps.

## Main definitions

* `ClarkMorrisonWalker.IsChainComparison`: the identification of chains;
  `ClarkMorrisonWalker.statesEquiv`: the one made state by state.
* `ClarkMorrisonWalker.IsChainComparison.homologyEquiv`: the isomorphism of the parts.

## Main results

* `ClarkMorrisonWalker.IsChainComparison.of_states`: identifications made state by state;
  `ClarkMorrisonWalker.statesEquiv_matrixAct`: maps given entry by entry agree on chains.
* `ClarkMorrisonWalker.IsChainComparison.homologyEquiv_map`: naturality.
* `ClarkMorrisonWalker.IsChainComparison.gradedEulerChar_eq`.
-/

noncomputable section

open CategoryTheory

namespace ClarkMorrisonWalker

open Canon (LinkDiagram)
open Canon.ClarkMorrisonWalker (KhChains KhHomology khDegree khDifferential khCycles
  khHomologyClass khChainsMap khAct StateLayer StateHom TautologicalModule HasHomogeneousEdges
  dottedMap)

variable {R : Type} [CommRing R] {ω : Rˣ}
  (C : CochainComplex (Mat_ (DisCob R ω)) ℤ) (s : ∀ r, (C.X r).ι → ℤ)

section states

variable {D D' : LinkDiagram} {M N : Mat_ (DisCob R ω)} {r r' : ℤ} (e : M.ι ≃ StateLayer D r)
  (ψ : ∀ p, (DisCob.emptyTautological R ω).obj (M.X p) ≃ₗ[R]
    TautologicalModule R ω (Canon.ClarkMorrisonWalker.disorientedSmoothing D (e p).1))
  (e' : N.ι ≃ StateLayer D' r')
  (ψ' : ∀ q, (DisCob.emptyTautological R ω).obj (N.X q) ≃ₗ[R]
    TautologicalModule R ω (Canon.ClarkMorrisonWalker.disorientedSmoothing D' (e' q).1))

/-- Families over the summands as families over the states. -/
def statesEquiv : (∀ p, (DisCob.emptyTautological R ω).obj (M.X p)) ≃ₗ[R] KhChains R ω D r :=
  (LinearEquiv.piCongrRight ψ).trans
    (LinearEquiv.piCongrLeft R
      (fun B : StateLayer D r =>
        (TautologicalModule R ω (Canon.ClarkMorrisonWalker.disorientedSmoothing D B.1) : Type 1)) e)

theorem statesEquiv_apply (v : ∀ p, (DisCob.emptyTautological R ω).obj (M.X p)) (p : M.ι) :
    statesEquiv e ψ v (e p) = ψ p (v p) :=
  Equiv.piCongrLeft_apply_apply (fun B : StateLayer D r =>
    (TautologicalModule R ω (Canon.ClarkMorrisonWalker.disorientedSmoothing D B.1) : Type 1)) e _ p


/-- Matrices with corresponding entries act alike. -/
theorem statesEquiv_matrixAct (x : M ⟶ N)
    (y : ∀ (B : StateLayer D r) (B' : StateLayer D' r'), StateHom R ω B.1 B'.1)
    (h : ∀ p q v, ψ' q ((DisCob.emptyTautological R ω).map (x p q) v) =
      ψ p v ≫ dottedMap (y (e p) (e' q)))
    (v : ∀ p, (DisCob.emptyTautological R ω).obj (M.X p)) :
    statesEquiv e' ψ' (matrixAct x v) = khAct y (statesEquiv e ψ v) := by
  funext B
  obtain ⟨q, rfl⟩ := e'.surjective B
  rw [statesEquiv_apply, matrixAct_apply, map_sum, Canon.ClarkMorrisonWalker.khAct_apply]
  refine (Finset.sum_congr rfl fun p _ => h p q (v p)).trans ?_
  refine Eq.trans ?_ (e.sum_comp fun A => statesEquiv e ψ v A ≫ dottedMap (y A (e' q)))
  exact Finset.sum_congr rfl fun p _ => by rw [statesEquiv_apply]

end states

variable (LD : LinkDiagram)

/-- Linear isomorphisms from the chains of a complex onto the chains of a diagram, respecting
quantum degrees and differentials. -/
structure IsChainComparison (Ψ : ∀ r, Chains C r ≃ₗ[R] KhChains R ω LD r) : Prop where
  /-- The chains of a degree go onto those of that degree. -/
  map_homogeneousChains : ∀ r j, (homogeneousChains (C.X r) (s r) j).map (Ψ r).toLinearMap =
    khDegree R ω LD r j
  /-- The differentials agree. -/
  map_chainsD : ∀ r r' v, r + 1 = r' →
    Ψ r' (chainsD C r r' v) = khDifferential R ω LD r r' (Ψ r v)

variable {C s LD} {Ψ : ∀ r, Chains C r ≃ₗ[R] KhChains R ω LD r}

namespace IsChainComparison

/-- An identification made at each summand, with the entries of the differential agreeing, is
one of chains. -/
theorem of_states (e : ∀ r, (C.X r).ι ≃ StateLayer LD r)
    (ψ : ∀ r p, (DisCob.emptyTautological R ω).obj ((C.X r).X p) ≃ₗ[R]
      TautologicalModule R ω (Canon.ClarkMorrisonWalker.disorientedSmoothing LD (e r p).1))
    (hdeg : ∀ r j p v, v ∈ DisCob.ofDegree R ω (j - s r p) DisorientedSmoothing.empty
        (DisCob.smoothing ((C.X r).X p)) ↔
      ψ r p v ∈ Submodule.span R {z | ∃ f : Canon.ClarkMorrisonWalker.DisorientedSurface
          Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty
          (Canon.ClarkMorrisonWalker.disorientedSmoothing LD (e r p).1),
        f.degree + Canon.ClarkMorrisonWalker.stateShift LD (e r p).1 = j ∧
          z = Canon.ClarkMorrisonWalker.DisorientedLocalCob.ofSurface f})
    (hd : ∀ r r', r + 1 = r' → ∀ p q v,
      ψ r' q ((DisCob.emptyTautological R ω).map (C.d r r' p q) v) =
        ψ r p v ≫ dottedMap
          (Canon.ClarkMorrisonWalker.edgeMap ω LD (e r p).1 (e r' q).1)) :
    IsChainComparison C s LD fun r => statesEquiv (e r) (ψ r) where
  map_homogeneousChains r j := by
    ext w
    refine (Submodule.mem_map_equiv _).trans (Submodule.mem_pi.trans ?_)
    refine Iff.trans ?_ Submodule.mem_pi.symm
    simp only [Set.mem_univ, forall_const]
    refine Iff.trans (forall_congr' fun p => ?_) (e r).forall_congr_right
    refine (hdeg r j p _).trans (Iff.of_eq (congrArg (· ∈ _) ?_))
    refine (statesEquiv_apply (e r) (ψ r) _ p).symm.trans ?_
    exact congrFun (LinearEquiv.apply_symm_apply _ w) (e r p)
  map_chainsD r r' v hr :=
    statesEquiv_matrixAct (e r) (ψ r) (e r') (ψ r') (C.d r r')
      (fun (B : StateLayer LD r) (B' : StateLayer LD r') =>
        Canon.ClarkMorrisonWalker.edgeMap ω LD B.1 B'.1) (hd r r' hr) v

variable (hΨ : IsChainComparison C s LD Ψ)

include hΨ in
/-- The cycles of a degree go to those of that degree. -/
theorem mem_khCycles_iff {r j : ℤ} {x : Chains C r} :
    Ψ r x ∈ khCycles R ω LD r j ↔ x ∈ homogeneousCycles C s r j := by
  refine and_congr ?_ ?_
  · rw [← hΨ.map_homogeneousChains r j]
    refine (Submodule.mem_map_equiv _).trans ?_
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · show khDifferential R ω LD r (r + 1) (Ψ r x) = 0 ↔ chainsD C r (r + 1) x = 0
    rw [← hΨ.map_chainsD r (r + 1) x rfl]
    exact LinearEquiv.map_eq_zero_iff _

/-- The class in the part of its degree of a cycle of a degree. -/
def partClass (C : CochainComplex (Mat_ (DisCob R ω)) ℤ) (s : ∀ r, (C.X r).ι → ℤ) (r j : ℤ) :
    homogeneousCycles C s r j →ₗ[R] homologyPart C s r j :=
  (cycleClass C r ∘ₗ Submodule.inclusion inf_le_right).codRestrict _ fun x =>
    map_cycleClass_eq_homologyPart C s r j ▸ LinearMap.mem_range_self _ x

/-- Every class of a degree is that of a cycle of the degree. -/
theorem partClass_surjective (r j : ℤ) : Function.Surjective (partClass C s r j) := by
  rintro ⟨y, hy⟩
  rw [← map_cycleClass_eq_homologyPart] at hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨x, rfl⟩

include hΨ in
/-- The class of the image of a cycle of a degree. -/
theorem exists_khClass (r j : ℤ) : ∃ Φ : homogeneousCycles C s r j →ₗ[R] KhHomology R ω LD r j,
    Function.Surjective Φ ∧ ∀ x, Φ x = khHomologyClass ⟨Ψ r x.1, hΨ.mem_khCycles_iff.2 x.2⟩ := by
  refine ⟨khHomologyClass ∘ₗ ((Ψ r).toLinearMap ∘ₗ Submodule.subtype _).codRestrict _
    fun x => hΨ.mem_khCycles_iff.2 x.2, fun y => ?_, fun x => rfl⟩
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨⟨(Ψ r).symm w.1, hΨ.mem_khCycles_iff.1 (by simp)⟩,
    congrArg khHomologyClass (Subtype.ext (LinearEquiv.apply_symm_apply _ _))⟩

include hΨ in
/-- A cycle of a degree has class zero in one form exactly when it has in the other. -/
theorem ker_partClass (hLD : HasHomogeneousEdges R ω LD) {r j : ℤ}
    {Φ : homogeneousCycles C s r j →ₗ[R] KhHomology R ω LD r j}
    (hΦ : ∀ x, Φ x = khHomologyClass ⟨Ψ r x.1, hΨ.mem_khCycles_iff.2 x.2⟩) :
    LinearMap.ker (partClass C s r j) = LinearMap.ker Φ := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, hΦ, ← Submodule.coe_eq_zero]
  refine (cycleClass_eq_zero_iff C _).trans (Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm)
  show _ ↔ Ψ r x.1 ∈ Submodule.map (khDifferential R ω LD (r - 1) r) (khDegree R ω LD (r - 1) j)
  constructor
  · rintro ⟨u, hu⟩
    have hd := hΨ.map_chainsD (r - 1) r u (sub_add_cancel r 1)
    rw [hu] at hd
    obtain ⟨u', hu', e⟩ := Canon.ClarkMorrisonWalker.exists_mem_khDegree_of_khDifferential_mem
      hLD (u := Ψ (r - 1) u) (hd ▸ (hΨ.mem_khCycles_iff.2 x.2).1)
    exact ⟨u', hu', e.trans hd.symm⟩
  · rintro ⟨w, -, hw⟩
    refine ⟨(Ψ (r - 1)).symm w, (Ψ r).injective ?_⟩
    rw [hΨ.map_chainsD _ _ _ (sub_add_cancel r 1), LinearEquiv.apply_symm_apply, hw]
    rfl

/-- The part of a bidegree is the homology of that bidegree of the diagram. -/
def homologyEquiv (hLD : HasHomogeneousEdges R ω LD) (r j : ℤ) :
    homologyPart C s r j ≃ₗ[R] KhHomology R ω LD r j :=
  ((partClass C s r j).quotKerEquivOfSurjective (partClass_surjective r j)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (hΨ.ker_partClass hLD (hΨ.exists_khClass r j).choose_spec.2) ≪≫ₗ
    (hΨ.exists_khClass r j).choose.quotKerEquivOfSurjective (hΨ.exists_khClass r j).choose_spec.1

/-- The isomorphism takes the class of a cycle to the class of its image. -/
theorem homologyEquiv_partClass (hLD : HasHomogeneousEdges R ω LD) {r j : ℤ}
    (x : homogeneousCycles C s r j) :
    hΨ.homologyEquiv hLD r j (partClass C s r j x) =
      khHomologyClass ⟨Ψ r x.1, hΨ.mem_khCycles_iff.2 x.2⟩ := by
  simp only [homologyEquiv, LinearEquiv.trans_apply]
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, (hΨ.exists_khClass r j).choose_spec.2]

section map

variable {C' : CochainComplex (Mat_ (DisCob R ω)) ℤ} {s' : ∀ r, (C'.X r).ι → ℤ}
  {LD' : LinkDiagram} {Ψ' : ∀ r, Chains C' r ≃ₗ[R] KhChains R ω LD' r}
  (hΨ' : IsChainComparison C' s' LD' Ψ')
  {h : Canon.ClarkMorrisonWalker.IsSquareZero R ω LD}
  {h' : Canon.ClarkMorrisonWalker.IsSquareZero R ω LD'}

include hΨ hΨ' in
/-- Corresponding chain maps of a degree induce corresponding maps of the parts. -/
theorem homologyEquiv_map (hLD : HasHomogeneousEdges R ω LD)
    (hLD' : HasHomogeneousEdges R ω LD') (φ : C ⟶ C')
    {φ' : Canon.ClarkMorrisonWalker.disorientedComplex LD h ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex LD' h'}
    (hφ : ∀ r v, Ψ' r ((DisCob.sumFunctor R ω).map (φ.f r) v) = khChainsMap φ' r (Ψ r v))
    {d : ℤ} {θ : ∀ r j j', KhHomology R ω LD r j →ₗ[R] KhHomology R ω LD' r j'}
    (hθ : Canon.ClarkMorrisonWalker.IsInducedMap φ' d θ) (r j : ℤ) (x : homologyPart C s r j) :
    ∃ hx : (khFunctor R ω r).map φ x.1 ∈ homologyPart C' s' r (j + d),
      hΨ'.homologyEquiv hLD' r (j + d) ⟨_, hx⟩ = θ r j (j + d) (hΨ.homologyEquiv hLD r j x) := by
  obtain ⟨v, rfl⟩ := partClass_surjective r j x
  obtain ⟨w, hw, e⟩ := (hθ r j).1 ⟨Ψ r v.1, hΨ.mem_khCycles_iff.2 v.2⟩
  have hmem : (DisCob.sumFunctor R ω).map (φ.f r) v.1 ∈ homogeneousCycles C' s' r (j + d) := by
    refine hΨ'.mem_khCycles_iff.1 ?_
    rw [hφ]
    exact hw ▸ w.2
  have hval : (khFunctor R ω r).map φ (partClass C s r j v).1 =
      (partClass C' s' r (j + d) ⟨_, hmem⟩).1 := by
    show (((khChains R ω).obj C).homologyπ r ≫ HomologicalComplex.homologyMap
        ((khChains R ω).map φ) r) (cycleLift C r ⟨v.1, v.2.2⟩) = _
    rw [HomologicalComplex.homologyπ_naturality]
    refine congrArg (((khChains R ω).obj C').homologyπ r) ?_
    apply (ModuleCat.mono_iff_injective (((khChains R ω).obj C').iCycles r)).1 inferInstance
    refine (congr($(HomologicalComplex.cyclesMap_i ((khChains R ω).map φ) r).hom _)).trans ?_
    refine (congrArg (((khChains R ω).map φ).f r) (iCycles_cycleLift C _)).trans ?_
    exact Eq.symm (iCycles_cycleLift C' ⟨_, hmem.2⟩)
  refine ⟨hval ▸ (partClass C' s' r (j + d) ⟨_, hmem⟩).2, ?_⟩
  rw [show (⟨(khFunctor R ω r).map φ (partClass C s r j v).1, _⟩ :
      homologyPart C' s' r (j + d)) = partClass C' s' r (j + d) ⟨_, hmem⟩ from Subtype.ext hval,
    hΨ'.homologyEquiv_partClass, hΨ.homologyEquiv_partClass, e]
  exact congrArg khHomologyClass (Subtype.ext ((hφ r v.1).trans hw.symm))

end map

include hΨ in
/-- The parts of finitely many bidegrees are nonzero when that holds for the diagram. -/
theorem finite_setOf_nontrivial (hLD : HasHomogeneousEdges R ω LD)
    (hfin : {p : ℤ × ℤ | Nontrivial (KhHomology R ω LD p.1 p.2)}.Finite) :
    {p : ℤ × ℤ | Nontrivial (homologyPart C s p.1 p.2)}.Finite :=
  hfin.subset fun p (_ : Nontrivial _) => (hΨ.homologyEquiv hLD p.1 p.2).symm.toEquiv.nontrivial

include hΨ in
/-- The graded Euler characteristic is that of the diagram. -/
theorem gradedEulerChar_eq (hLD : HasHomogeneousEdges R ω LD) :
    Module.gradedEulerChar R (fun r j => homologyPart C s r j) =
      Canon.ClarkMorrisonWalker.khEulerChar R ω LD :=
  finsum_congr fun p => by
    rw [(hΨ.homologyEquiv hLD p.1 p.2).finrank_eq, LaurentPolynomial.single_eq_C_mul_T]

end IsChainComparison

end ClarkMorrisonWalker
