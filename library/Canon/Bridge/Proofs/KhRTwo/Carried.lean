/-
Maps of foam complexes as maps of labelled states.
-/
import Canon.Bridge.Proofs.KhRTwo.OneInteger
import Canon.Lemmas.FloerLinks.FoamKom
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal

/-!
# Carried maps

Comparisons of the foam complexes of two drawn links with the labelled states of their mirror
images carry linear maps of the first to linear maps of the second.

## Main definitions

* `KhRTwo.carry`: the carried map.

## Main results

* `KhRTwo.carry_apply`: the carried map follows the comparisons.
* `KhRTwo.IsComparison.eq_or_eq_neg`: comparisons are unique up to one sign.
-/

noncomputable section

open FoamCat GlFoam Set
open Canon.LinkHomology

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink} {φ : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X}
  {φ' : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y} {s : ℤ → ℤ}

/-- A generator is reached from the chains of its two degrees. -/
theorem IsComparison.exists_apply_eq_single (h : IsComparison X φ)
    (g : KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram) :
    ∃ x ∈ X.diagram.chainPart 2 ℤ g.homologicalDegree (-g.quantumDegree),
      φ g.homologicalDegree x = Pi.single g 1 := by
  obtain ⟨x, hx⟩ : ∃ x, φ g.homologicalDegree x = Pi.single g 1 := by
    refine (h.mem_range_iff _ _).2 fun g' hg' => Pi.single_eq_of_ne (fun e => hg' ?_) _
    subst e
    rfl
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (X.diagram.chainPart 2 ℤ g.homologicalDegree) x).1
    ((X.diagram.iSup_chainPart 2 ℤ g.homologicalDegree).ge Submodule.mem_top)
  refine ⟨f (-g.quantumDegree), hf _, funext fun g' => ?_⟩
  have hdeg : ∀ j, j ≠ -g'.quantumDegree → φ g.homologicalDegree (f j) g' = 0 := fun j hj => by
    by_contra h0
    exact hj (neg_eq_iff_eq_neg.1 (h.quantumDegree _ _ _ (hf j) g' h0).symm)
  by_cases hg : g'.quantumDegree = g.quantumDegree
  · have hsum : φ g.homologicalDegree (f.sum fun _ y => y) g' =
        ∑ j ∈ f.support, φ g.homologicalDegree (f j) g' := by
      rw [← Finset.sum_apply]
      exact congrFun (map_sum (φ g.homologicalDegree) _ _) g'
    rw [← hx, hsum]
    rw [← hg]
    refine (Finset.sum_eq_single (-g'.quantumDegree) (fun j _ hj => hdeg j hj) fun hn => ?_).symm
    rw [Finsupp.notMem_support_iff.1 hn]
    exact congrFun (map_zero (φ g.homologicalDegree)) g'
  · rw [Pi.single_eq_of_ne fun e => hg (congrArg _ e)]
    exact hdeg _ fun e => hg (neg_injective e).symm

/-- A chain over a generator, of its degrees. -/
def IsComparison.lift (h : IsComparison X φ)
    (g : KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram) :
    X.diagram.Chain 2 ℤ g.homologicalDegree :=
  (h.exists_apply_eq_single g).choose

/-- **The carried map**: the map of labelled states that linear maps of the foam complexes give
under comparisons. -/
def carry (h : IsComparison X φ) (φ' : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y)
    (T : ∀ i, X.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] Y.diagram.Chain 2 ℤ (s i)) :
    MirrorChains X →ₗ[ℤ] MirrorChains Y :=
  (Pi.basisFun ℤ _).constr ℤ fun g => φ' _ (T _ (h.lift g))

/-- The carried map of a generator. -/
theorem carry_single (h : IsComparison X φ)
    (T : ∀ i, X.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] Y.diagram.Chain 2 ℤ (s i))
    (g : KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram) :
    carry h φ' T (Pi.single g 1) = φ' _ (T _ (h.lift g)) := by
  classical
  rw [carry, ← Pi.basisFun_apply, Module.Basis.constr_basis]

/-- Linear maps take chains with the same image to chains with the same image. -/
theorem IsComparison.apply_eq_apply (h : IsComparison X φ) (h' : IsComparison Y φ') {i i' : ℤ}
    (T : X.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] Y.diagram.Chain 2 ℤ i')
    {x y : X.diagram.Chain 2 ℤ i} (hxy : φ i x = φ i y) : φ' i' (T x) = φ' i' (T y) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, h'.apply_eq_zero_iff]
  rw [← sub_eq_zero, ← map_sub, h.apply_eq_zero_iff] at hxy
  have := Submodule.mem_map_of_mem (f := T) hxy
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

/-- The carried map follows the comparisons. -/
theorem carry_apply (h : IsComparison X φ) (h' : IsComparison Y φ')
    (T : ∀ i, X.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] Y.diagram.Chain 2 ℤ (s i)) (i : ℤ)
    (x : X.diagram.Chain 2 ℤ i) : carry h φ' T (φ i x) = φ' (s i) (T i x) := by
  classical
  obtain ⟨y, hy, hT⟩ : ∃ y, φ i y = φ i x ∧ carry h φ' T (φ i x) = φ' (s i) (T i y) := by
    have hz := (h.mem_range_iff i _).1 ⟨x, rfl⟩
    generalize φ i x = z at hz
    have hsum : z = ∑ g, z g • (Pi.single g 1 : MirrorChains X) := by
      funext g
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Finset.sum_induction _ (fun z => ∃ y, φ i y = z ∧ carry h φ' T z = φ' (s i) (T i y))
      ?_ ⟨0, map_zero _, by rw [map_zero, map_zero, map_zero]⟩ fun g _ => ?_
    · rintro _ _ ⟨y, rfl, hy⟩ ⟨y', rfl, hy'⟩
      exact ⟨y + y', map_add _ _ _, by rw [map_add, hy, hy', map_add, map_add]⟩
    · by_cases hg : g.homologicalDegree = i
      · subst hg
        refine ⟨z g • h.lift g, ?_, ?_⟩
        · rw [map_zsmul, IsComparison.lift, (h.exists_apply_eq_single g).choose_spec.2]
        · rw [map_zsmul, carry_single, map_zsmul, map_zsmul]
      · rw [hz g hg, zero_smul]
        exact ⟨0, map_zero _, by rw [map_zero, map_zero, map_zero]⟩
  rw [hT]
  exact h.apply_eq_apply h' (T i) hy

/-- Linear maps that agree on the images of all foam chains are equal. -/
theorem IsComparison.hom_ext (h : IsComparison X φ) {M : Type*} [AddCommGroup M]
    {E E' : MirrorChains X →ₗ[ℤ] M} (hE : ∀ i x, E (φ i x) = E' (φ i x)) : E = E' := by
  classical
  refine (Pi.basisFun ℤ _).ext fun g => ?_
  obtain ⟨x, -, hx⟩ := h.exists_apply_eq_single g
  rw [Pi.basisFun_apply, ← hx, hE]

/-- The carried map of a chain map is a chain map. -/
theorem khovanovDifferential_comp_carry (h : IsComparison X φ) (h' : IsComparison Y φ') {d : ℤ}
    (F : GradedChainMap 2 X.diagram Y.diagram d) :
    khovanovDifferential ℤ (mirrorDrawn Y).diagram ∘ₗ carry h φ' F.toFun =
      carry h φ' F.toFun ∘ₗ khovanovDifferential ℤ (mirrorDrawn X).diagram :=
  h.hom_ext fun i x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, carry_apply h h', h'.comm, h.comm,
      carry_apply h h']
    exact congrArg _ (LinearMap.congr_fun (F.comm i (i + 1)) x)

/-- The carried map of a map of quantum degree `d` lowers the quantum degree by `d`. -/
theorem exists_of_carry_apply_ne_zero (h : IsComparison X φ) (h' : IsComparison Y φ') {d : ℤ}
    {T : ∀ i, X.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] Y.diagram.Chain 2 ℤ (s i)}
    (hT : ∀ i j, ∀ x ∈ X.diagram.chainPart 2 ℤ i j, T i x ∈ Y.diagram.chainPart 2 ℤ (s i) (j + d))
    {v g'} (hv : carry h φ' T v g' ≠ 0) : ∃ g, v g ≠ 0 ∧
      s g.homologicalDegree = g'.homologicalDegree ∧ g.quantumDegree - d = g'.quantumDegree := by
  classical
  have hsum : v = ∑ g, v g • (Pi.single g 1 : MirrorChains X) := by
    funext g
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum, map_sum, Finset.sum_apply] at hv
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  obtain ⟨x, hx, hxg⟩ := h.exists_apply_eq_single g
  rw [map_zsmul, Pi.smul_apply, ← hxg, carry_apply h h'] at hg
  refine ⟨g, left_ne_zero_of_smul hg, ?_, ?_⟩
  · by_contra hne
    exact right_ne_zero_of_smul hg
      ((h'.mem_range_iff _ _).1 ⟨_, rfl⟩ g' fun e => hne e.symm)
  · rw [h'.quantumDegree _ _ _ (hT _ _ x hx) g' (right_ne_zero_of_smul hg)]
    ring

/-- Homotopic foam maps give maps that agree on homology. -/
theorem eqOnHomology_carry (h : IsComparison X φ) (h' : IsComparison Y φ') {d d' : ℤ}
    {F : GradedChainMap 2 X.diagram Y.diagram d} {G : GradedChainMap 2 X.diagram Y.diagram d'}
    (hFG : FloerLinks.FoamKom.IsHomotopic F G) :
    EqOnHomology ℤ (carry h φ' F.toFun) (carry h φ' G.toFun) := by
  obtain ⟨-, H, -, -, hH⟩ := hFG.symm
  have hcast : ∀ {i i' : ℤ} (_ : i' = i) (j : ℤ) (x : X.diagram.Chain 2 ℤ j),
      φ' i' (H j i' x) = φ' i (H j i x) := by rintro i _ rfl j x; rfl
  have hcast' : ∀ {i i' : ℤ} (_ : i' = i) (j : ℤ) (x : Y.diagram.Chain 2 ℤ j),
      φ' i' (Y.diagram.differential 2 ℤ j i' x) = φ' i (Y.diagram.differential 2 ℤ j i x) := by
    rintro i _ rfl j x; rfl
  refine EqOnHomology.of_homotopy (l := carry h φ' fun i => H i (i - 1))
    (h.hom_ext fun i x => ?_)
  rw [LinearMap.sub_apply, carry_apply h h', carry_apply h h', LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, carry_apply h h', h'.comm, h.comm,
    carry_apply h h', hcast (add_sub_cancel_right i 1), hcast' (sub_add_cancel i 1), ← map_sub,
    ← map_add]
  exact congrArg _ (LinearMap.congr_fun (hH i) x)

/-- The carried map of the identity. -/
theorem carry_id (h : IsComparison X φ) : carry h φ (fun _ => LinearMap.id) = LinearMap.id :=
  h.hom_ext fun i x => by rw [carry_apply h h]; rfl

/-- The carried map of a composite. -/
theorem carry_comp {W : DrawnLink} {χ : ∀ i, W.diagram.Chain 2 ℤ i →+ MirrorChains W}
    (h : IsComparison X φ) (h' : IsComparison Y φ') (h'' : IsComparison W χ)
    (T : ∀ i, X.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] Y.diagram.Chain 2 ℤ i)
    (T' : ∀ i, Y.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] W.diagram.Chain 2 ℤ i) :
    carry h χ (fun i => (T' i).comp (T i)) = carry h' χ T' ∘ₗ carry h φ' T :=
  h.hom_ext fun i x => by
    rw [carry_apply h h'', LinearMap.comp_apply, LinearMap.comp_apply, carry_apply h h',
      carry_apply h' h'']

open Canon.LinkCobordism (drawnBracket) in
/-- The foam map agrees with the formal map if the carried map does so on cycles. -/
theorem agreesUnder_of_carry (h : IsComparison X φ) (h' : IsComparison Y φ') {d : ℤ}
    {F : GradedChainMap 2 X.diagram Y.diagram d}
    {ψ : drawnBracket (mirrorDrawn X) ⟶ drawnBracket (mirrorDrawn Y)}
    (hF : ∃ (ε : ℤˣ) (m : ℤ), m ≠ 0 ∧ ∀ z, khovanovDifferential ℤ (mirrorDrawn X).diagram z = 0 →
      m • (carry h φ' F.toFun z - (ε : ℤ) • formalChains ℤ ψ z) ∈
        LinearMap.range (khovanovDifferential ℤ (mirrorDrawn Y).diagram)) :
    AgreesUnder φ φ' F ψ := by
  obtain ⟨ε, m, hm, hz⟩ := hF
  refine ⟨ε, m, hm, fun i x hx => ?_⟩
  have e := carry_apply h h' F.toFun i x
  rw [← e]
  exact hz _ hx

end KhRTwo

end
