/-
Changes of triangulation as runs of framed local systems.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.SystemRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.ChartChange
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.DiagonalExchange
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.Invariance
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.AlikeChain
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.FaceNames
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.HomeomorphChain
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.LiftedSquare
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.LoopFree

/-!
# Changes of triangulation as runs of framed local systems

Triangulations joined by a run of mutations give a run of the identity of framed local systems,
and so do renamings of faces and exchanges through triangulations without self-folded faces.
These runs keep every frozen vertex at its position on its boundary interval.

## Main statements

* `GarsideBaxter.DonaldsonThomas.IsRunBetween.isTrackedRun`: joined triangulations.
* `GarsideBaxter.DonaldsonThomas.isTrackedRun_renamedFaces`: renamed faces.
* `GarsideBaxter.DonaldsonThomas.isTrackedRun_of_isProperExchange`: one exchange.
* `GarsideBaxter.DonaldsonThomas.isTrackedRun_of_orientedAlike`: triangulations oriented alike.
* `GarsideBaxter.DonaldsonThomas.isTrackedRun_pushforward_of_preservesOn`: the transport by a
  homeomorphism.
-/

open Cluster FockGoncharov Surface FareySet FareySet.IdealTriangulation

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {F E F' E' : Type*}
  [Fintype F] [Fintype F'] {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {T' : IdealTriangulation ↥((P : Set M)ᶜ) F' E'}

/-- **Triangulations joined by a run of mutations** give a run of the identity. -/
theorem IsRunBetween.isTrackedRun {ks : List (InnerVertex T.side m)}
    {σ : InnerVertex T'.side m ≃ InnerVertex T.side m} (h : IsRunBetween T T' m ks σ) :
    IsTrackedRun T T' id (SystemRel.id m P) :=
  isSystemRunWith_of_isRegularRun h.1 fun K _ _ x L _ hL hreg =>
    ⟨⟨L, rfl⟩, fun _ e => e ▸ h.2 K L x hL hreg⟩

omit [Fintype F] [Fintype F'] in
/-- A renaming of the faces keeps the boundary intervals and the positions on them. -/
theorem isBoundaryTracked_renamedFaces (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (φ : F' ≃ F) :
    IsBoundaryTracked T (renamedFaces T φ) id
      ((faceRenaming T.side φ).vertexEquiv : Quot (VertexGlued (renamedFaces T φ).side m) ≃ _) :=
  SideIso.isBoundaryTracked (T := renamedFaces T φ) (T' := T) _ fun f k _ => by
    rw [IdealTriangulation.edgeSet_side, IdealTriangulation.edgeSet_side]
    show T.faceMap (φ f) '' {x | (x : Fin 3 → ℝ) (k + 0 + 2) = 0} = _
    rw [add_zero]
    rfl

/-- **A renaming of the faces** is a run of the identity. -/
theorem isTrackedRun_renamedFaces (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (φ : F' ≃ F) :
    IsTrackedRun T (renamedFaces T φ) id (SystemRel.id m P) :=
  ⟨[], renamingEquiv T.side φ,
    (faceRenaming T.side φ).isSeedRun (isBoundaryTracked_renamedFaces T φ),
    1, one_ne_zero, fun _ _ _ x _ _ _ hL => ⟨⟨_, rfl⟩, fun _ e =>
      e ▸ (hasInnerCoordinates_renamedFaces T φ x).2 hL⟩⟩

/-- **A renaming of the faces, backwards**, is a run of the identity. -/
theorem isTrackedRun_of_renamedFaces (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (φ : F' ≃ F) :
    IsTrackedRun (renamedFaces T φ) T id (SystemRel.id m P) :=
  ⟨[], (renamingEquiv T.side φ).symm,
    ((faceRenaming T.side φ).isSeedRun (isBoundaryTracked_renamedFaces T φ)).symm
      fun _ hτ h => h.symm hτ,
    1, one_ne_zero, fun _ _ _ x _ _ _ hL => ⟨⟨_, rfl⟩, fun _ e => e ▸ by
      refine (hasInnerCoordinates_renamedFaces T φ _).1 ?_
      exact (funext fun v => congrArg x (Equiv.symm_apply_apply _ v) :
        (fun v => x ((renamingEquiv T.side φ).symm (renamingEquiv T.side φ v))) = x).symm ▸ hL⟩⟩

omit [Fintype F] [Fintype F'] in
/-- **An exchange between triangulations without self-folded faces is a run** of the identity. -/
theorem isTrackedRun_of_isProperExchange {g b : ℕ} (hM : IsOfType M g b 0) (hm : 2 ≤ m) {n : ℕ}
    {ι : Type*} {A B : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι}
    (hA : ∀ f, Function.Injective (A.side f)) (h : IsProperExchange A B) :
    IsTrackedRun A B id (SystemRel.id m P) := by
  have := hM.compactSpace
  have := hM.t2Space
  obtain ⟨f₁, f₂, k₁, k₂, hf, hd, rfl, hB⟩ := h
  obtain ⟨G, C, _, _, _, X, _, _, _, p, cusp, U, π, hπ, hL⟩ := exists_markedLift hM A
  obtain ⟨i, a, b, c, d, hsq, e₁, e₂⟩ := exists_isFlippableSquare_of_isMate U hπ
    (q := (f₁, k₁)) (q' := (f₂, k₂)) ⟨fun h => hf (congrArg Prod.fst h), hd⟩ (hA _) (hA _)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e₁
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e₂
  obtain ⟨ks, σ, hrun⟩ := exists_isRunBetween_diagonalExchange hsq hπ hL hm hA hf hd hB
  exact hrun.isTrackedRun

omit [Fintype F] [Fintype F'] in
/-- **Exchanges through triangulations without self-folded faces** give a run of the identity. -/
theorem isTrackedRun_of_reflTransGen {g b : ℕ} (hM : IsOfType M g b 0) (hm : 2 ≤ m) {n : ℕ}
    {ι : Type*} {A B : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι}
    (hA : ∀ f, Function.Injective (A.side f)) (h : Relation.ReflTransGen IsProperExchange A B) :
    IsTrackedRun A B id (SystemRel.id m P) ∧ ∀ f, Function.Injective (B.side f) := by
  induction h with
  | refl => exact ⟨isTrackedRun_id A, hA⟩
  | @tail C D _ hCD ih =>
    refine ⟨(ih.1.comp (isTrackedRun_of_isProperExchange hM hm ih.2 hCD)).congr
      fun K _ _ _ L _ L' => ?_, ?_⟩
    · simp [SystemRel.comp, SystemRel.id]
    · obtain ⟨-, -, -, -, -, -, -, hD⟩ := hCD
      exact hD

/-- **A triangulation without loops at a puncture, joined by a run.** -/
theorem exists_loopFree_isTrackedRun [CompactSpace M] [T2Space M] {g b : ℕ}
    (hM : IsOfType M g b 0) (hm : 2 ≤ m) {p : M}
    (hpi : p ∉ TopManifold.boundary 2 M) (hP : 2 ≤ P.card)
    (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (hT : ∀ f, Function.Injective (T.side f)) :
    ∃ T' : IdealTriangulation ↥((P : Set M)ᶜ) F E,
      (∀ f, Function.Injective (T'.side f)) ∧
      (∀ f k l, (cornerPoint T' (f, k) : M) = p → (cornerPoint T' (f, l) : M) = p → k = l) ∧
      IsTrackedRun T T' id (SystemRel.id m P) := by
  set φ := (Fintype.equivFin F).symm
  obtain ⟨T₁, hchain, hT₁, hfree⟩ :=
    exists_loopFree hM hpi hP (renamedFaces T φ) fun f => hT (φ f)
  refine ⟨renamedFaces T₁ φ.symm, fun f => hT₁ _, fun f k l hk hl => ?_, ?_⟩
  · exact hfree (φ.symm f) k l ((cornerTendsto_iff T₁).2 hk) ((cornerTendsto_iff T₁).2 hl)
  · refine (((isTrackedRun_renamedFaces T φ).comp
      (isTrackedRun_of_reflTransGen hM hm (fun f => hT (φ f)) hchain).1).comp
      (isTrackedRun_renamedFaces T₁ φ.symm)).congr fun K _ _ _ L _ L' => ?_
    simp [SystemRel.comp, SystemRel.id]


/-- **The transport by a homeomorphism that preserves the orientation is a run.** -/
theorem isTrackedRun_pushforward_of_preservesOn [CompactSpace M] [T2Space M] {g b : ℕ}
    (hM : IsOfType M g b 0) {o : TopManifold.Orientation 2 M} (hm : 2 ≤ m)
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (hT : ∀ f, Function.Injective (T.side f)) (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    (ho : o.PreservesOn o h Set.univ) :
    IsTrackedRun T T (fun key => (h ⁻¹' key.1, key.2)) (SystemRel.pushforward m h hh) := by
  set e := (Fintype.equivFin F).symm
  set μ := renamedFaces T e
  have hμ : ∀ f, Function.Injective (μ.side f) := fun f => hT (e f)
  obtain ⟨G, C, _, _, _, X, _, _, _, p, cusp, -, U, π, π', Ψ, φ, σ, μ', -, -, -, -, -, hUπ, hUL,
    hπ', hL', hchain⟩ := exists_exchanges_homeomorph hM h hh ho μ hμ
  have := locallyPathConnectedSpace_compl hM P
  obtain ⟨τ, hτ⟩ := exists_isRunBetween_of_cornerMaps (T := mappedTriangulation h hh μ)
    (T' := μ') U m σ.symm U.label_smul hUπ hUL (fun _ _ hq => exists_adjacent_corners hUπ
      U.label_smul U.exists_smul_eq U.not_crosses U.isFareyAction.btw_smul hq) hπ' hL'
  refine (isTrackedRun_renamedFaces T e).conj (isTrackedRun_pushforward ((hτ.isTrackedRun.comp
    ((isTrackedRun_of_reflTransGen hM hm hμ hchain).1.symm_id (by omega))).congr
      fun K _ _ _ L _ L' => ?_)) (isTrackedRun_of_renamedFaces T e)
  simp [SystemRel.comp, SystemRel.id]

/-- **Triangulations oriented alike are joined by a run** of the identity: the seeds of the
`m`-triangulations of one oriented surface form one mutation class, and the run is the change of
coordinates of framed local systems. -/
theorem isTrackedRun_of_orientedAlike [CompactSpace M] [T2Space M] {g b : ℕ}
    (hM : IsOfType M g b 0) {o : TopManifold.Orientation 2 M} (hm : 2 ≤ m)
    {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'}
    (hT : ∀ f, Function.Injective (T.side f)) (hT' : ∀ f, Function.Injective (T'.side f))
    {D : Type u} [TopologicalSpace D] {τ : Surface.IdealTriangulation D Unit (Fin 3)}
    {o₀ : TopManifold.Orientation 2 D} {χ : F → D → ↥((P : Set M)ᶜ)}
    {χ' : F' → D → ↥((P : Set M)ᶜ)} (hχ : T.IsFaceMapFamily τ χ) (hχ' : T'.IsFaceMapFamily τ χ')
    (ho : ∀ f, o₀.PreservesOn o (fun x => (χ f x : M)) Set.univ)
    (ho' : ∀ f, o₀.PreservesOn o (fun x => (χ' f x : M)) Set.univ) :
    IsTrackedRun T T' id (SystemRel.id m P) := by
  set e := (Fintype.equivFin F).symm
  set e' := (Fintype.equivFin F').symm
  obtain ⟨G, C, _, _, _, X, _, _, _, p, cusp, U, ν, μ'', π, π', hπ, hL, hπ', hL', hchain⟩ :=
    exists_exchanges_alike hM (μ := renamedFaces T e) (μ' := renamedFaces T' e')
      (fun f => hT (e f)) (fun f => hT' (e' f)) (χ := fun f => χ (e f)) (χ' := fun f => χ' (e' f))
      (fun f x => hχ (e f) x) (fun f x => hχ' (e' f) x) (fun f => ho (e f)) (fun f => ho' (e' f))
  have := locallyPathConnectedSpace_compl hM P
  obtain ⟨σ, hrun⟩ := exists_isRunBetween_of_cornerMaps (T := μ'') (T' := renamedFaces T' e') U m
    ν U.label_smul hπ hL (fun _ _ hq => exists_adjacent_corners hπ
      U.label_smul U.exists_smul_eq U.not_crosses U.isFareyAction.btw_smul hq) hπ' hL'
  refine ((((isTrackedRun_renamedFaces T e).comp
    (isTrackedRun_of_reflTransGen hM hm (fun f => hT (e f)) hchain).1).comp
      hrun.isTrackedRun).comp (isTrackedRun_of_renamedFaces T' e')).congr fun K _ _ _ L _ L' => ?_
  simp [SystemRel.comp, SystemRel.id]

end GarsideBaxter.DonaldsonThomas
