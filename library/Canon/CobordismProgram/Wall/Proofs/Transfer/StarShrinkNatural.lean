import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkFamilyNatural
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkStart
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarShrink

/-!
# The shrink across the wall is natural

The positions of the blown stages with the first one kept apart are carried along by the blown
change between two charts of a star.  So the families of the shrink across the wall agree on faces
whatever the charts, as those of the plain shrink do.  When the fold is on the wall both shrinks
start at the same family.

## Main results

* `CobordismProgram.Transfer.collarShrinkFamily_eq_reindex`: independence of the chart, naturality.
* `CobordismProgram.Transfer.collarShrinkFamily_eq_shrinkFamily`: the start.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral (labelType CriticalData)
open CobordismGeneral.Generation (Coord BirthChart BlowStage IsMemberChange axisBlow blowSpan
  blowParam blowCoords blowDom scaledDom)
open CobordismGeneral.Sites (inclLinear_fst)
open scoped ContDiff Topology

noncomputable section

-- The jets hold iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {j N N' m : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- **The blown change keeps the positions across the wall.** -/
theorem inclLinear_collarBlowPos {P R : Type} [TopologicalSpace P] [TopologicalSpace R]
    {φ : Coord (j + 2) × P → (Fin N → ℝ) × Coord (j + 2)}
    {φ' : Coord (j + 2) × P → (Fin N' → ℝ) × Coord (j + 2)}
    {dom dom' : Set (Coord (j + 2) × P)} (hdom : IsOpen dom) (hφ : IsSmoothAlongFibres φ dom)
    (hφ' : IsSmoothAlongFibres φ' dom') {S : BlowStage P R} {z : Coord (j + 2) × R}
    {ψ : Coord (j + 2) → Coord (j + 2)} (hψ : IsMemberChange p φ φ' dom dom' (S.base z.2) ψ)
    (hz : S.lift z ∈ scaledDom p dom) (t : Coord (j + 2)) :
    inclLinear (j + 2) (blowCoords j N' + 1) (collarBlowPos p φ' S
        (CobordismGeneral.Generation.blownChange p ψ (z.1, S.base z.2, S.scale z.2), z.2), t) =
      inclLinear (j + 2) (blowCoords j N + 1) (collarBlowPos p φ S z, t) := by
  have hu : (z.1, S.base z.2, S.scale z.2) ∈ blowDom p dom := hz
  simp only [collarBlowPos, hψ.blownChange_self hdom hu]
  refine inclLinear_collarPosition_congr (hψ.inclLinear_axisBlow hdom hφ hφ' hu) fun i ↦ ?_
  have e := hψ.point_eq _ hu.1
  rw [hψ.apply_single _ hu.1] at e
  rw [inclLinear_fst, inclLinear_fst]
  exact ((inclLinear_fst _ _ i).symm.trans
    (congrArg (fun e : Ambient (j + 2) ↦ e.1 i) e)).trans (inclLinear_fst _ _ i)

variable {a a' b : SimplexCategory} {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  {τ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a'}
  {C : BirthChart p Q σ} {C' : BirthChart p Q τ}

/-- **The families of the shrink across the wall depend neither on the chart nor on pulling
back.** -/
theorem collarShrinkFamily_eq_reindex (f : a' ⟶ a)
    (hτ : τ = σ.reindex some (fun _ ↦ OrderHom.id) f)
    {R R' : Type} [TopologicalSpace R] [T2Space R] [TopologicalSpace R'] [T2Space R']
    {S : BlowStage (Canon.TopologicalSimplex a.len) R}
    {S' : BlowStage (Canon.TopologicalSimplex a'.len) R'}
    {D : MovingGrid (Canon.TopologicalSimplex a.len) k}
    {D' : MovingGrid (Canon.TopologicalSimplex a'.len) k}
    (hA : (C.shrinkPatches S D).IsPlaced (D.comap S.base))
    (hA' : (C'.shrinkPatches S' D').IsPlaced (D'.comap S'.base))
    (hS : (collarShrinkPatches C S D).IsPlaced (D.comap S.base))
    (hS' : (collarShrinkPatches C' S' D').IsPlaced (D'.comap S'.base))
    (e : C(R', R)) (hD : D' = D.comap (Canon.TopologicalSimplex.map f))
    (hbase : ∀ w, Canon.TopologicalSimplex.map f (S'.base w) = S.base (e w))
    (hshift : ∀ w, S'.shift w = S.shift (e w)) (hscale : ∀ w, S'.scale w = S.scale (e w))
    (hfactor : ∀ w, S'.factor w = S.factor (e w))
    (g : C(Canon.TopologicalSimplex b.len, R')) :
    collarShrinkFamily hS' g = collarShrinkFamily hS (e.comp g) := by
  refine labelled_reposition_eq hA' hA hS' hS (C'.continuousOn_shrinkTag S' D')
    (C.continuousOn_shrinkTag S D)
    (C.shrinkFamily_eq_reindex C' f hτ hA hA' e hD hbase hshift hscale hfactor g)
    (φ := blowParam p C'.map C'.func S') (fun _ ↦ rfl) (φ' := blowParam p C.map C.func S)
    (fun _ ↦ rfl) (ψ := collarBlowPos p C'.map S') (fun _ ↦ rfl)
    (ψ' := collarBlowPos p C.map S) (fun _ ↦ rfl) fun u u' s hu hu' he ↦ ?_
  subst hτ
  obtain ⟨ψ, hψ₀⟩ := (C.reindex f).exists_isMemberChange C' (S'.base (g s))
  set φ : Coord (j + 2) × Canon.TopologicalSimplex a'.len → (Fin C.size → ℝ) × Coord (j + 2) :=
    fun q ↦ C.map (q.1, Canon.TopologicalSimplex.map f q.2)
  set dom : Set (Coord (j + 2) × Canon.TopologicalSimplex a'.len) :=
    {q | (q.1, Canon.TopologicalSimplex.map f q.2) ∈ C.dom}
  have hdomr : (C.reindex f).dom = dom := C.dom_reindex f
  have hψ : IsMemberChange p φ C'.map dom C'.dom (S'.base (g s)) ψ := hdomr ▸ hψ₀
  have hpatch : CobordismGeneral.Generation.IsAxisPatch p
      (CobordismGeneral.Sites.gridOf (σ.reindex some (fun _ ↦ OrderHom.id) f).family.intervals)
      dom (fun q ↦ (φ q).2) (fun q ↦ C.func (q.1, Canon.TopologicalSimplex.map f q.2)) :=
    hdomr ▸ (C.reindex f).isAxisPatch
  have hφ : IsSmoothAlongFibres φ dom :=
    C.isPatch.smooth.pullback (Canon.TopologicalSimplex.map f).continuous
  obtain ⟨i, hi⟩ := mem_iUnion.1 hu'
  obtain ⟨i', hi'⟩ := mem_iUnion.1 hu
  have hz : S'.lift (u', g s) ∈ scaledDom p dom := by
    have h := hi.1.1
    simp only [BlowStage.lift, ContinuousMap.comp_apply, ← hbase, ← hscale, ← hfactor] at h
    exact h
  have hpos : collarBlowPos p φ S' (u', g s) = collarBlowPos p C.map S (u', e (g s)) := by
    simp only [collarBlowPos, ← hbase, ← hshift, ← hscale, ← hfactor]
    rfl
  have hparam : blowParam p φ (fun q ↦ C.func (q.1, Canon.TopologicalSimplex.map f q.2)) S'
      (u', g s) = blowParam p C.map C.func S (u', e (g s)) := by
    simp only [blowParam, BlowStage.lift, ← hbase, ← hshift, ← hscale, ← hfactor]
    rfl
  -- the coordinates in the other chart are the changed ones
  have hz' : S'.lift (CobordismGeneral.Generation.blownChange p ψ
      (u', S'.base (g s), S'.scale (g s)), g s) ∈ scaledDom p C'.dom :=
    hψ.blownChange_mem hpatch.isOpen (hz : (u', S'.base (g s), S'.scale (g s)) ∈ blowDom p dom)
  have hc := IsMemberChange.inclLinear_blowParam hpatch C'.isAxisPatch hφ C'.isPatch.smooth
    (S := S') (z := (u', g s)) hψ hz
  rw [hparam] at hc
  obtain rfl := CobordismGeneral.Generation.injOn_blowParam C'.isAxisPatch C'.isPatch.smooth
    C'.isPatch.injOn C'.isPatch.injective_fibreDeriv hz' hi'.1.1
    (LeftInverse.injective projLinear_inclLinear (hc.trans he))
  rw [ContinuousMap.comp_apply, ← hpos]
  exact (inclLinear_collarBlowPos hpatch.isOpen hφ C'.isPatch.smooth hψ hz 0).symm

variable {T : Type} [TopologicalSpace T] [T2Space T]
  {S : BlowStage (Canon.TopologicalSimplex a.len) T}
  {D : MovingGrid (Canon.TopologicalSimplex a.len) k}
  (hA : (C.shrinkPatches S D).IsPlaced (D.comap S.base))
  (hS : (collarShrinkPatches C S D).IsPlaced (D.comap S.base))
  (g : C(Canon.TopologicalSimplex b.len, T))

/-- **Both shrinks start at the same family** when the fold is on the wall. -/
theorem collarShrinkFamily_eq_shrinkFamily (hwall : FoldOnWall σ) (h₀ : ∀ t, S.shift (g t) = 0)
    (h₁ : ∀ t, S.scale (g t) = 1) (h₂ : ∀ t, S.factor (g t) = 1) :
    collarShrinkFamily hS g = C.shrinkFamily hA g := by
  refine CobordismGeneral.Sites.labelled_congr_point hS (C.continuousOn_shrinkTag S D) g hA
    (C.continuousOn_shrinkTag S D) g (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl
    (fun β u t hu ↦ ?_) (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  have hd : (u, S.base (g t)) ∈ C.dom := by simpa [BlowStage.lift, h₁ t] using hu.1.1.2
  change inclLinear (j + 2) (blowCoords j C.size) (blowParam p C.map C.func S (u, g t)) =
    inclLinear (j + 2) (blowCoords j C.size + 1)
      (collarBlowPos p C.map S (u, g t), (blowParam p C.map C.func S (u, g t)).2)
  have e := CobordismGeneral.Generation.inclLinear_blowParam_start C.isAxisPatch
    (h₀ t) (h₁ t) (h₂ t) hd
  have et : (blowParam p C.map C.func S (u, g t)).2 = (C.map (u, S.base (g t))).2 :=
    congrArg Prod.snd e
  rw [e, et]
  simp only [collarBlowPos, h₀, h₁, h₂]
  refine (inclLinear_collarPosition_start (x := (C.map (u, S.base (g t))).1) ?_ ?_).symm
  · exact chartHead_single hwall hu.1.1.1
  · rw [CobordismGeneral.Generation.axisBlow_one, Prod.fst_sub]

end CobordismProgram.Transfer
