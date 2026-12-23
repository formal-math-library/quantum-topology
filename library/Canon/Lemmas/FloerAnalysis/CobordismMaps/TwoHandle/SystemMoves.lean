/-
The map of a move read in the system is the identity.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.SystemSlide

/-!
# Moves in the systems

Let a chain map between two readings of one manifold keep the structures and induce, on each
structure, the isomorphism of the system between the two vertices, as the triangle map of an
isotopy or a handleslide does.  Then it is the identity on the module of all structures.  So a
two-handle map does not change when its outgoing diagram is moved.

## Main results

* `FloerAnalysis.TwoHandle.readingMap_eq_id`: the map of a move is the identity.
* `FloerAnalysis.TwoHandle.readingMap_eq_of_inducesMove`: invariance under a move.
* `FloerAnalysis.TwoHandle.readingMap_eq_of_commuting`: invariance under moves at both ends.
-/

noncomputable section

open scoped Manifold ContDiff Polynomial DirectSum
open HeegaardFloer HeegaardFloer.PolynomialHomology Set

namespace FloerAnalysis.TwoHandle

open FlavourLevels

section Lof

variable {R ι : Type*} [Semiring R] [DecidableEq ι] {M N : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (M i)] [∀ i, Module R (N i)]

/-- A componentwise isomorphism on one summand. -/
private theorem mapRange_lof (e : ∀ i, M i ≃ₗ[R] N i) (i : ι) (x : M i) :
    DFinsupp.mapRange.linearEquiv e (DirectSum.lof R ι M i x) = DirectSum.lof R ι N i (e i x) :=
  DFinsupp.mapRange_single (hf := fun j => map_zero (e j))

end Lof

section Blocks

variable {X X' : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {D' : AnalyticDiagram X'.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  [Finite D.Generator] [Finite D'.Generator]
  {σ : D.Generator → X.SpinClass} {σ' : D'.Generator → X'.SpinClass}
  {φ : D.Generator → D'.Generator → ℤ → ZMod 2}
  (H : IsLabelledMap (diagramCount D J) (diagramCount D' J') φ σ σ')

omit [Finite D'.Generator] in
include H in
/-- `U` commutes with the differential on the source. -/
private theorem commute_source (s : X.SpinClass) :
    Commute (lowerLevel (ZMod 2) (σ ⁻¹' {s} : Set D.Generator) Flavour.hat.levels)
      (levelDifferential (restrictCoeff (diagramCount D J) (σ ⁻¹' {s}) (σ ⁻¹' {s}))
        Flavour.hat.levels) :=
  LinearMap.ext fun v => lowerLevel_levelMap Flavour.hat
    (isSummable_hat_plus
      (c := restrictCoeff (diagramCount D J) (σ ⁻¹' {s}) (σ ⁻¹' {s}))
      fun x y => H.source_neg x.1 y.1).1 (fun x y => H.source_neg x.1 y.1) v

omit [Finite D.Generator] in
include H in
/-- `U` commutes with the differential on the target. -/
private theorem commute_target (t : X'.SpinClass) :
    Commute (lowerLevel (ZMod 2) (σ' ⁻¹' {t} : Set D'.Generator) Flavour.hat.levels)
      (levelDifferential (restrictCoeff (diagramCount D' J') (σ' ⁻¹' {t}) (σ' ⁻¹' {t}))
        Flavour.hat.levels) :=
  LinearMap.ext fun v => lowerLevel_levelMap Flavour.hat
    (isSummable_hat_plus
      (c := restrictCoeff (diagramCount D' J') (σ' ⁻¹' {t}) (σ' ⁻¹' {t}))
      fun x y => H.target_neg x.1 y.1).1 (fun x y => H.target_neg x.1 y.1) v

include H in
/-- The image of a cycle of one label is a cycle. -/
private theorem cycle_image (s : X.SpinClass) (t : X'.SpinClass) {v}
    (hv : levelDifferential (restrictCoeff (diagramCount D J) (σ ⁻¹' {s}) (σ ⁻¹' {s}))
      Flavour.hat.levels v = 0) :
    levelDifferential (restrictCoeff (diagramCount D' J') (σ' ⁻¹' {t}) (σ' ⁻¹' {t}))
      Flavour.hat.levels (levelMap (restrictCoeff φ (σ ⁻¹' {s}) (σ' ⁻¹' {t}))
        Flavour.hat.levels v) = 0 := by
  change levelMap _ _ (levelMap _ _ v) = 0
  rw [H.block_comm s t, show levelMap _ Flavour.hat.levels v = 0 from hv, map_zero]

/-- A component with no entries is zero. -/
theorem blockMap_eq_zero (s : X.SpinClass) (t : X'.SpinClass)
    (h : ∀ x y n, σ x = s → σ' y = t → φ x y n = 0) (a : blockHomology (diagramCount D J) σ s) :
    blockMap H s t a = 0 := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (commute_source H s) a
  rw [blockMap_cycleClass H s t (commute_source H s) (commute_target H t) v hv
    (cycle_image H s t hv)]
  refine (cycleClass_eq_zero _).2 ⟨0, (map_zero _).trans ?_⟩
  have hz : restrictCoeff φ (σ ⁻¹' {s}) (σ' ⁻¹' {t}) = fun _ _ _ => 0 :=
    funext₃ fun x y n => h x.1 y.1 n x.2 y.2
  rw [hz, show levelMap (fun (_ : (σ ⁻¹' {s} : Set D.Generator))
      (_ : (σ' ⁻¹' {t} : Set D'.Generator)) (_ : ℤ) => (0 : ZMod 2)) Flavour.hat.levels = 0 from
    Finsupp.lhom_ext fun p r => by simp [levelMap]]
  rfl

/-- A component is the map that its counts induce, for any description of the two sets. -/
theorem homologyCongr_blockMap {A : Set D.Generator} {B : Set D'.Generator} {s : X.SpinClass}
    {t : X'.SpinClass} (hA : σ ⁻¹' {s} = A) (hB : σ' ⁻¹' {t} = B)
    (m : D.homology J Flavour.hat A →ₗ[(ZMod 2)[X]] D'.homology J' Flavour.hat B)
    (hm : InducesOnHomology (levelMap (restrictCoeff φ A B) Flavour.hat.levels) m)
    (a : blockHomology (diagramCount D J) σ s) :
    homologyCongr D' J' Flavour.hat hB (blockMap H s t a) =
      m (homologyCongr D J Flavour.hat hA a) := by
  subst hA hB
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (commute_source H s) a
  obtain ⟨hfv, e⟩ := hm.2.2 v ((mem_stableCycles (commute_source H s)).2 hv)
  exact (blockMap_cycleClass H s t (commute_source H s) (commute_target H t) v hv
    (cycle_image H s t hv)).trans e.symm

end Blocks

variable {X X' : BasedThreeManifold} {A : Reading X'} {B : Reading X'}
  {μ : (A.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (B.diagram.Generator →₀ ZMod 2)}
  {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ' : ∀ (s : X'.SpinClass) (n n' : FloerVertex X' Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  (hΦ : ∀ s, IsTransitiveSystem (Φ s)) (hΦ' : ∀ s, IsTransitiveSystem (Φ' s))

/-- A chain map between two readings of one manifold that keeps the structures and induces the
isomorphisms of the system. -/
structure InducesMove (μ : (A.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2]
      (B.diagram.Generator →₀ ZMod 2))
    (Φ' : ∀ (s : X'.SpinClass) (n n' : FloerVertex X' Flavour.hat s),
      n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop where
  /-- It keeps the structures. -/
  label : ∀ x y, μ (Finsupp.single x 1) y ≠ 0 → A.label x = B.label y
  /-- On each structure it induces the isomorphism of the system. -/
  induces : ∀ s, InducesOnHomology
    (levelMap (restrictCoeff (entryCoeff μ) (A.diagram.spinGenerators s)
      (B.diagram.spinGenerators s)) Flavour.hat.levels)
    (Φ' s (diagramVertex A.diagram A.path A.inclusion_basepoint A.isAdmissible A.mem_generic s)
      (diagramVertex B.diagram B.path B.inclusion_basepoint B.isAdmissible B.mem_generic s)
      ).toLinearMap

open Classical in
/-- **The map of a move is the identity.** -/
theorem readingMap_eq_id (hμ : μ ∘ₗ A.differential = B.differential ∘ₗ μ)
    (hmove : InducesMove μ Φ') : readingMap hΦ' hΦ' hμ = LinearMap.id := by
  have H := Reading.isLabelledMap hμ
  set a := diagramVertex A.diagram A.path A.inclusion_basepoint A.isAdmissible A.mem_generic
    with ha
  set b := diagramVertex B.diagram B.path B.inclusion_basepoint B.isAdmissible B.mem_generic
    with hb
  have key : ∀ s v, spinSumMap A.preimage_label B.preimage_label (Reading.isLabelledMap hμ)
      (DirectSum.lof (ZMod 2)[X] X'.SpinClass (fun s => (a s).floerGroup) s v) =
      DirectSum.lof (ZMod 2)[X] X'.SpinClass (fun s => (b s).floerGroup) s
        (Φ' s (a s) (b s) v) := by
    intro s v
    obtain ⟨u, rfl⟩ := (blockEquiv A.preimage_label s).surjective v
    have hs : (DFinsupp.mapRange.linearEquiv
        (β₁ := fun s => blockHomology (diagramCount A.diagram A.path) A.label s)
        (blockEquiv A.preimage_label)).symm
          (DirectSum.lof (ZMod 2)[X] X'.SpinClass (fun s => (a s).floerGroup) s
            (blockEquiv A.preimage_label s u)) =
        DirectSum.lof (ZMod 2)[X] X'.SpinClass
          (fun s => blockHomology (diagramCount A.diagram A.path) A.label s) s u :=
      (LinearEquiv.symm_apply_eq _).2 (mapRange_lof
        (M := fun s => blockHomology (diagramCount A.diagram A.path) A.label s)
        (blockEquiv A.preimage_label) s u).symm
    refine (congrArg (fun z => DFinsupp.mapRange.linearEquiv
      (β₁ := fun t => blockHomology (diagramCount B.diagram B.path) B.label t)
      (blockEquiv B.preimage_label) (sumMap H z)) hs).trans ?_
    refine (congrArg _ (sumMap_lof H s u)).trans ?_
    have hsum : ∑ t ∈ labels B.label, DirectSum.lof (ZMod 2)[X] X'.SpinClass
          (fun t => blockHomology (diagramCount B.diagram B.path) B.label t) t (blockMap H s t u) =
        DirectSum.lof (ZMod 2)[X] X'.SpinClass
          (fun t => blockHomology (diagramCount B.diagram B.path) B.label t) s
          (blockMap H s s u) := by
      refine Finset.sum_eq_single s (fun t _ hts => ?_) fun hs => ?_
      · rw [blockMap_eq_zero H s t (fun x y n hx hy => ?_) u]
        · exact map_zero _
        · by_contra hne
          rw [entryCoeff] at hne
          split_ifs at hne with hn
          · exact hts (hy.symm.trans ((hmove.label x y hne).symm.trans hx))
          · exact hne rfl
      · rw [blockMap_eq_zero H s s (fun x y n _ hy => absurd ((Set.finite_range _).mem_toFinset.2
          ⟨y, hy⟩) hs) u]
        exact map_zero _
    refine (congrArg _ hsum).trans ((mapRange_lof
      (M := fun t => blockHomology (diagramCount B.diagram B.path) B.label t)
      (blockEquiv B.preimage_label) s (blockMap H s s u)).trans ?_)
    exact congrArg (DirectSum.lof (ZMod 2)[X] X'.SpinClass (fun s => (b s).floerGroup) s)
      (homologyCongr_blockMap H (A.preimage_label s) (B.preimage_label s) _ (hmove.induces s) u)
  refine (systemMap_eq_of_intertwines hΦ' hΦ' a b b b
    (G := LinearMap.id) (DirectSum.linearMap_ext (ZMod 2)[X] fun s => LinearMap.ext fun v => ?_)
    ).trans (systemMap_id hΦ' b)
  show changeVertices Φ' a b (DirectSum.lof (ZMod 2)[X] X'.SpinClass
      (fun s => (a s).floerGroup) s v) =
    changeVertices Φ' b b (spinSumMap A.preimage_label B.preimage_label (Reading.isLabelledMap hμ)
      (DirectSum.lof (ZMod 2)[X] X'.SpinClass (fun s => (a s).floerGroup) s v))
  rw [key]
  refine (DFinsupp.mapRange_single (hf := fun _ => map_zero _)).trans
    (Eq.trans ?_ (DFinsupp.mapRange_single (hf := fun _ => map_zero _)).symm)
  exact congrArg (DFinsupp.single s)
    ((congrArg (fun e : (b s).floerGroup ≃ₗ[(ZMod 2)[X]] (b s).floerGroup => e _)
      ((hΦ' s).1 (b s))).symm)

variable {C : Reading X} {φ : (C.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2]
    (A.diagram.Generator →₀ ZMod 2)}
  {χ : (C.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (B.diagram.Generator →₀ ZMod 2)}

/-- **Invariance under a move** of the outgoing diagram. -/
theorem readingMap_eq_of_inducesMove (hφ : φ ∘ₗ C.differential = A.differential ∘ₗ φ)
    (hμ : μ ∘ₗ A.differential = B.differential ∘ₗ μ)
    (hχ : χ ∘ₗ C.differential = B.differential ∘ₗ χ)
    (h : homologyMap μ hμ ∘ₗ homologyMap φ hφ = homologyMap χ hχ)
    (hmove : InducesMove μ Φ') :
    readingMap hΦ hΦ' hφ = readingMap hΦ hΦ' hχ :=
  readingMap_eq_of_move hΦ hΦ' hφ hμ hχ h (readingMap_eq_id hΦ' hμ hmove)

/-- **Invariance under moves at both ends**: chain maps which commute on homology with the maps
of moves of the two diagrams give one map. -/
theorem readingMap_eq_of_commuting {C' : Reading X}
    {ν : (C.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.diagram.Generator →₀ ZMod 2)}
    {ψ : (C'.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (B.diagram.Generator →₀ ZMod 2)}
    (hν : ν ∘ₗ C.differential = C'.differential ∘ₗ ν)
    (hμ : μ ∘ₗ A.differential = B.differential ∘ₗ μ)
    (hφ : φ ∘ₗ C.differential = A.differential ∘ₗ φ)
    (hψ : ψ ∘ₗ C'.differential = B.differential ∘ₗ ψ)
    (h : homologyMap μ hμ ∘ₗ homologyMap φ hφ = homologyMap ψ hψ ∘ₗ homologyMap ν hν)
    (hmu : InducesMove μ Φ') (hnu : InducesMove ν Φ) :
    readingMap hΦ hΦ' hφ = readingMap hΦ hΦ' hψ := by
  have h₁ := readingMap_comp hΦ hΦ hΦ' hν hψ (comp_comm hν hψ) (homologyMap_comp hν hψ).symm
  have h₂ := readingMap_comp hΦ hΦ' hΦ' hφ hμ (comp_comm hν hψ)
    (h.trans (homologyMap_comp hν hψ).symm)
  rw [readingMap_eq_id hΦ hν hnu, LinearMap.comp_id] at h₁
  rw [readingMap_eq_id hΦ' hμ hmu, LinearMap.id_comp] at h₂
  exact h₂.trans h₁.symm

end FloerAnalysis.TwoHandle

end
