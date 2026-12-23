/-
Khovanov homology of drawn records in terms of labelled states.
-/
import Canon.Bridge.Proofs.LevineZemke.HeightParts
import Canon.Lasagna.KhovanovTheory.Proofs.CobordismMap
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.RecordChains

/-!
# Classes of labelled states

The chains of a drawn record are the labelled states of its code, with the differential and the
degrees.  So cycles of labelled states have classes in the Khovanov homology of the record, and the
maps of cobordisms are on classes, up to one sign, their formal values.

## Main definitions and results

* `KhRTwo.cycleStates`, `KhRTwo.cycleClass`: the labelled states and the class of a cycle.
* `KhRTwo.cycleClass_eq_zero_iff`: the cycles of class zero.
* `KhRTwo.mem_khPart_iff`: the parts of the quantum degrees.
* `KhRTwo.exists_sign_khMap_cycleClass`: the maps of cobordisms.
-/

noncomputable section

open CategoryTheory BarNatan Lasagna
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open BarNatan.OrientedTangleDiagram (layerStateEquiv)
open Canon.LinkHomology (Chains KhovanovGenerator formalChains heightPart heightPart_mem
  khovanovChains khovanovDifferential khovanovDifferential_mem_heightChains sum_heightPart
  heightChains)
open FurtherProofs.ExoticSurfaces TopologicalFour.BallSurfaces

namespace KhRTwo

/-- A boundary of one height is the boundary of a chain of one height less. -/
theorem exists_mem_heightChains_of_mem_range {D : Canon.LinkDiagram} (hD : D.IsPlanar) {r : ℤ}
    {v : Chains ℤ D} (hv : v ∈ heightChains ℤ D r)
    (h : v ∈ LinearMap.range (khovanovDifferential ℤ D)) :
    ∃ u ∈ heightChains ℤ D (r - 1), khovanovDifferential ℤ D u = v := by
  obtain ⟨w, rfl⟩ := h
  refine ⟨heightPart ℤ D (r - 1) w, heightPart_mem _ w, funext fun g => ?_⟩
  by_cases hg : g.homologicalDegree = r
  swap
  · exact (khovanovDifferential_mem_heightChains hD (heightPart_mem (r - 1) w) g
      (by omega)).trans (hv g hg).symm
  have h := congrFun (congrArg (khovanovDifferential ℤ D) (sum_heightPart w)) g
  rw [map_sum, Finset.sum_apply] at h
  rw [Finset.sum_eq_single (r - 1)
    (fun s _ hs => khovanovDifferential_mem_heightChains hD (heightPart_mem s w) g fun e =>
      hs (by omega))
    fun hr => ?_] at h
  · exact h
  · have : heightPart ℤ D (r - 1) w = 0 := funext fun g' =>
      congrArg (fun f : Chains ℤ D →ₗ[ℤ] ℤ => f w)
        (if_neg fun e => hr (Finset.mem_image.2 ⟨g', Finset.mem_univ _, e⟩))
    simp [this]

variable (so : StateOrders) (M : DrawnRecord)

/-- The formal complex of a record. -/
abbrev recordKom : Kom (Mat_ (Cob3l 0)) :=
  (toKob 0).obj (khovanovBracket M.diagram Fin.instLinearOrder (so M.diagram))

/-- The integral chains of a record as labelled states of its code. -/
def states (r : ℤ) :
    (tqftComplex (recordKom so M)).X r →ₗ[ℤ] Chains ℤ M.frame.drawnDiagram.diagram where
  toFun := codeChains (recordIso so M) r
  map_add' := map_add _
  map_smul' n x :=
    (congrArg (codeChains (recordIso so M) r) (int_smul_eq_zsmul _ n x)).trans
      ((map_zsmul (codeChains (recordIso so M) r) n x).trans (int_smul_eq_zsmul _ n _).symm)

variable {so M} {r : ℤ}

theorem states_injective : Function.Injective (states so M r) := codeChains_injective r

theorem exists_states_eq {v : Chains ℤ M.frame.drawnDiagram.diagram}
    (hv : v ∈ heightChains ℤ M.frame.drawnDiagram.diagram r) : ∃ a, states so M r a = v :=
  exists_codeChains_eq hv

theorem states_mem (a : (tqftComplex (recordKom so M)).X r) :
    states so M r a ∈ heightChains ℤ M.frame.drawnDiagram.diagram r :=
  fun _ hg => layerChains_eq_zero _ hg

theorem khovanovDifferential_states (a : (tqftComplex (recordKom so M)).X r) :
    khovanovDifferential ℤ M.frame.drawnDiagram.diagram (states so M r a) =
      states so M (r + 1) ((tqftComplex (recordKom so M)).d r (r + 1) a) :=
  khovanovDifferential_codeChains r a

/-! ### Degrees -/

variable (M) in
/-- The labelled state of an enhanced state of a record. -/
def enhanced (s : M.diagram.LayerState r) (S : Finset (M.diagram.smoothing s.1).Loop) :
    KhovanovGenerator M.frame.drawnDiagram.diagram.toUnorientedDiagram :=
  ⟨M.diagram.stateSet s.1, stateLabelling _ S ∘ (codeCircle M s.1).symm⟩

include so in
/-- Every labelled state in one degree is that of an enhanced state. -/
theorem exists_enhanced_eq {g : KhovanovGenerator M.frame.drawnDiagram.diagram.toUnorientedDiagram}
    (hg : g.homologicalDegree = r) : ∃ s S, enhanced M (r := r) s S = g := by
  obtain ⟨B, x⟩ := g
  obtain ⟨i, hi⟩ := (M.diagram.columnEquiv (so M.diagram) r).surjective ⟨B, hg⟩
  obtain rfl : M.diagram.stateSet (layerStateEquiv (so M.diagram) r i).1 = B :=
    congrArg Subtype.val hi
  refine ⟨layerStateEquiv (so M.diagram) r i, (stateLabelling _).symm (x ∘ codeCircle M _), ?_⟩
  refine congrArg (KhovanovGenerator.mk _) (funext fun C => ?_)
  rw [Equiv.apply_symm_apply]
  exact congrArg x ((codeCircle M _).apply_symm_apply C)

/-- The quantum degree of an enhanced state. -/
theorem quantumDegree_enhanced (s : M.diagram.LayerState r)
    (S : Finset (M.diagram.smoothing s.1).Loop) :
    (enhanced M s S).quantumDegree (D := M.frame.drawnDiagram.diagram) =
      (M.diagram.smoothing s.1).stateDegree S +
        (r + M.diagram.numPositive - M.diagram.numNegative) := by
  have hn : M.frame.drawnDiagram.diagram.numNegative = M.diagram.numNegative :=
    M.diagram.numNegative_linkTangle
  have hp := M.diagram.numPositive_add_numNegative
  have hp' : M.frame.drawnDiagram.diagram.numPositive + M.frame.drawnDiagram.diagram.numNegative =
    M.diagram.numCrossings := by
    have h := Finset.card_filter_add_card_filter_not (s := .univ) fun c =>
      M.frame.drawnDiagram.diagram.isPositive c = true
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hs : ((M.diagram.stateSet s.1).card : ℤ) = r + M.diagram.numNegative := s.2
  have hsum : (M.diagram.smoothing s.1).stateDegree S =
      ∑ C, ((enhanced M s S).label C).degree := by
    rw [stateDegree_eq_sum_degree]
    exact (Equiv.sum_comp (codeCircle M s.1).symm fun l => (stateLabelling _ S l).degree).symm
  rw [hsum]
  show (∑ C, ((enhanced M s S).label C).degree) + ((M.diagram.stateSet s.1).card : ℤ) + _ -
    2 * _ = _
  omega

/-- The labelled states of a chain are its coefficients, up to the sign of the state. -/
theorem states_enhanced (a : (tqftComplex (recordKom so M)).X r)
    (i : Fin (cubeLayer M.diagram.Crossing M.diagram.numNegative r).card)
    (S : Finset (M.diagram.smoothing (layerStateEquiv (so M.diagram) r i).1).Loop) :
    states so M r a (enhanced M (layerStateEquiv (so M.diagram) r i) S) =
      (-1) ^ (M.diagram.stateSet (layerStateEquiv (so M.diagram) r i).1).card.choose 2 *
        formalSumCoords ((recordKom so M).obj.X r) a i S := by
  have h := recordChains_apply r (integralEquiv _ r a) (layerStateEquiv (so M.diagram) r i)
    (stateLabelling _ S ∘ (codeCircle M _).symm)
  rw [recordChains_integralEquiv, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
    Equiv.symm_apply_apply] at h
  refine h.trans (congrArg (_ * ·) ?_)
  refine (OrientedTangleDiagram.stateBasis_repr_layerStateEquiv ℤ (so M.diagram) r _ i _).trans ?_
  refine (formalSumBaseChange_tmul ℤ _ 1 a i _).trans ?_
  rw [one_mul, Int.cast_id]

/-- **The degrees agree.** -/
theorem mem_homogeneousChains_iff {j : ℤ} (a : (tqftComplex (recordKom so M)).X r) :
    a ∈ homogeneousChains (recordKom so M) r
        (j - (r + M.diagram.numPositive - M.diagram.numNegative)) ↔
      states so M r a ∈ khovanovChains ℤ M.frame.drawnDiagram.diagram r j := by
  have hhom : a ∈ homogeneousChains (recordKom so M) r
        (j - (r + M.diagram.numPositive - M.diagram.numNegative)) ↔
      ∀ (i : Fin (cubeLayer M.diagram.Crossing M.diagram.numNegative r).card)
        (S : Finset (M.diagram.smoothing (layerStateEquiv (so M.diagram) r i).1).Loop),
        formalSumCoords ((recordKom so M).obj.X r) a i S ≠ 0 →
          (M.diagram.smoothing (layerStateEquiv (so M.diagram) r i).1).stateDegree S =
            j - (r + M.diagram.numPositive - M.diagram.numNegative) := by
    refine (Submodule.mem_iInf _).trans (forall_congr' fun i => forall_congr' fun S => ?_)
    have e := congrFun (formalSumCoords_apply ((recordKom so M).obj.X r) a i) S
    exact ⟨fun h hne => h fun h0 => hne (e.trans h0),
      fun h hne => h fun h0 => hne (e.symm.trans h0)⟩
  rw [hhom]
  constructor
  · intro h g hg
    by_contra hne
    obtain ⟨s, S, rfl⟩ := exists_enhanced_eq (so := so) (by
      by_contra hr
      exact hne (states_mem a _ hr) : g.homologicalDegree = r)
    obtain ⟨i, rfl⟩ := (layerStateEquiv (so M.diagram) r).surjective s
    have e := h i S fun h0 => hne (by rw [states_enhanced, h0, mul_zero])
    refine hg ⟨?_, ?_⟩
    · by_contra hr
      exact hne (states_mem a _ hr)
    · rw [quantumDegree_enhanced, e]
      ring
  · intro h i S hS
    have hne : states so M r a (enhanced M (layerStateEquiv (so M.diagram) r i) S) ≠ 0 := by
      rw [states_enhanced]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hS
    have hdeg := (not_not.1 fun hn => hne (h _ hn)).2
    rw [quantumDegree_enhanced] at hdeg
    omega

/-! ### Classes -/

variable (so M r) in
/-- The class of a cycle of a record. -/
def cycleClass : (tqftComplex (recordKom so M)).cycles r →ₗ[ℤ] khTotal so M.diagram r :=
  ((tqftComplex (recordKom so M)).homologyπ r).hom

variable (so M r) in
/-- The labelled states of a cycle of a record. -/
def cycleStates : (tqftComplex (recordKom so M)).cycles r →ₗ[ℤ]
    Chains ℤ M.frame.drawnDiagram.diagram :=
  states so M r ∘ₗ ((tqftComplex (recordKom so M)).iCycles r).hom

theorem cycleStates_injective : Function.Injective (cycleStates so M r) :=
  states_injective.comp (ClarkMorrisonWalker.iCycles_injective r)

theorem khovanovDifferential_cycleStates (z : (tqftComplex (recordKom so M)).cycles r) :
    khovanovDifferential ℤ M.frame.drawnDiagram.diagram (cycleStates so M r z) = 0 :=
  (khovanovDifferential_states _).trans
    ((congrArg (states so M (r + 1)) (ClarkMorrisonWalker.d_iCycles z)).trans (map_zero _))

/-- Every cycle of labelled states in one degree is that of a cycle of the record. -/
theorem exists_cycleStates_eq {v : Chains ℤ M.frame.drawnDiagram.diagram}
    (hv : v ∈ heightChains ℤ M.frame.drawnDiagram.diagram r)
    (h : khovanovDifferential ℤ M.frame.drawnDiagram.diagram v = 0) :
    ∃ z, cycleStates so M r z = v := by
  obtain ⟨a, rfl⟩ := exists_states_eq (so := so) hv
  obtain ⟨z, rfl⟩ := ClarkMorrisonWalker.exists_iCycles_eq
    (states_injective (((khovanovDifferential_states a).symm.trans h).trans (map_zero _).symm))
  exact ⟨z, rfl⟩

/-- The class of a cycle is zero exactly when its labelled states are a boundary. -/
theorem cycleClass_eq_zero_iff {z : (tqftComplex (recordKom so M)).cycles r} :
    cycleClass so M r z = 0 ↔ cycleStates so M r z ∈
      LinearMap.range (khovanovDifferential ℤ M.frame.drawnDiagram.diagram) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
  refine (ClarkMorrisonWalker.homologyπ_eq_zero_iff z).trans ?_
  rw [add_sub_cancel_right]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨states so M q u, (khovanovDifferential_states u).trans (congrArg _ hu)⟩
  · intro h
    obtain ⟨u, hu, e⟩ := exists_mem_heightChains_of_mem_range
      (Canon.LinkHomology.isPlanar_diagram M.frame.drawnDiagram) (states_mem _) h
    rw [add_sub_cancel_right] at hu
    obtain ⟨a, rfl⟩ := exists_states_eq (so := so) hu
    exact ⟨a, states_injective ((khovanovDifferential_states a).symm.trans e)⟩

/-- The part of one quantum degree consists of the classes of the cycles of that degree. -/
theorem mem_khPart_iff {j : ℤ} {x : khTotal so M.diagram r} :
    x ∈ khPart so M.diagram r j ↔
      ∃ z, cycleStates so M r z ∈ khovanovChains ℤ M.frame.drawnDiagram.diagram r j ∧
        cycleClass so M r z = x :=
  Submodule.mem_map.trans (exists_congr fun z => and_congr_left fun _ =>
    mem_homogeneousChains_iff ((tqftComplex (recordKom so M)).iCycles r z))

/-- **The formal value of a cobordism acts on classes as its map**, up to one sign. -/
theorem exists_sign_khMap_cycleClass {N : DrawnRecord} {S : Knot.LinkCobordism M.link N.link}
    {ψ : drawnBracket M.frame.drawnDiagram ⟶ drawnBracket N.frame.drawnDiagram}
    (hψ : S.toSlab.IsFormalValue M.frame.toDrawing N.frame.toDrawing ((toKobUpToSign ℤ).map ψ)) :
    ∃ ε : ℤˣ, ∀ (r m : ℤ) (z : (tqftComplex (recordKom so M)).cycles r)
      (w : (tqftComplex (recordKom so N)).cycles r),
      m • (cycleStates so N r w - formalChains ℤ ψ (cycleStates so M r z)) ∈
          LinearMap.range (khovanovDifferential ℤ N.frame.drawnDiagram.diagram) →
      m • (cycleClass so N r w -
        (ε : ℤ) • (DrawnRecord.khMap so M N S r).hom (cycleClass so M r z)) = 0 := by
  obtain ⟨J, hμ, -⟩ := (DrawnRecord.exists_movie S).choose_spec
  set μ := (DrawnRecord.exists_movie S).choose
  obtain ⟨σ, hσ⟩ := exists_sign_codeChains_map (so := so) hμ hψ (e := recordIso so M)
    (e' := recordIso so N) (by rw [twistedIso_eq]; rfl) (by rw [twistedIso_eq]; rfl)
  refine ⟨σ, fun r m z w h => ?_⟩
  let f : tqftComplex (recordKom so M) ⟶ tqftComplex (recordKom so N) :=
    (chainSum.mapHomologicalComplex _).map (μ.map so).hom
  let z' := HomologicalComplex.cyclesMap f r z
  have hz' : cycleClass so N r z' = (μ.homologyMap khFunctor so r).hom (cycleClass so M r z) :=
    (congr($(HomologicalComplex.homologyπ_naturality f r).hom z)).symm
  have hd : cycleStates so N r z' - (σ : ℤ) • formalChains ℤ ψ (cycleStates so M r z) ∈
      LinearMap.range (khovanovDifferential ℤ N.frame.drawnDiagram.diagram) := by
    rw [show cycleStates so N r z' = codeChains (recordIso so N) r (f.f r
      ((tqftComplex (recordKom so M)).iCycles r z)) from
      congrArg (codeChains (recordIso so N) r) congr($(HomologicalComplex.cyclesMap_i f r).hom z)]
    exact hσ r _ (ClarkMorrisonWalker.d_iCycles z)
  have key : cycleClass so N r (m • (w - (σ : ℤ) • z')) = 0 := by
    refine cycleClass_eq_zero_iff.2 ?_
    have hσσ : (σ : ℤ) * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have e : cycleStates so N r (m • (w - (σ : ℤ) • z')) =
        m • (cycleStates so N r w - formalChains ℤ ψ (cycleStates so M r z)) -
          (m * σ) • (cycleStates so N r z' -
            (σ : ℤ) • formalChains ℤ ψ (cycleStates so M r z)) := by
      rw [map_zsmul, map_sub, map_zsmul, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul,
        mul_assoc, hσσ, mul_one]
      abel
    rw [e]
    exact sub_mem h (Submodule.smul_mem _ _ hd)
  rw [map_zsmul, map_sub, map_zsmul, hz'] at key
  exact key

end KhRTwo

end
