/-
Tangles that close to circles are rigid in the lowest degree between them.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.CircleRigid
import Canon.FoamCategories.Ball.Proofs.HeldLayered.CircleVectors
import Canon.Lemmas.FloerLinks.Locality.RigidArcs

/-!
# Rigidity from a closure

A pair of tangles without crossings is filled outside to a pair of diagrams without crossings,
whose resolutions are `k` and `k'` circles.  Colourings of these two that agree outside give one
pigment to each of `K` classes of segments, and every pair of colourings of any filling is seen
inside in such a pair.  By locality a tangle map is then known by its component between the two
closures, which in the degree that makes `d + (k + k') (1 - N)` equal to `2 K (1 - N)` is told by
one pigment.

## Main results

* `FloerLinks.LocalMaps.isRigid_of_closure`: **tangles that close to circles are rigid in the
  lowest degree.**
-/

noncomputable section

open GlFoam GlFoam.FoamBetween FoamCat
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.TangleMaps
open FloerLinks.Locality FloerLinks.Sweep

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' F F' : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {d : ℤ}

open Classical in
/-- Between diagrams without crossings a component moves degrees by that of the map. -/
theorem component_mem_part (hF : F.numCrossings = 0) (hF' : F'.numCrossings = 0)
    (f : GradedChainMap N F F' d) (r : F.State) (r' : F'.State) {j : ℤ}
    {x : StateSpace N ℤ (F.resolution r)} (hx : x ∈ StateSpace.part N ℤ (F.resolution r) j) :
    f.component r r' x ∈ StateSpace.part N ℤ (F'.resolution r') (j + d) := by
  by_cases hdeg : F'.stateDegree r' = F.stateDegree r
  swap
  · rw [component_eq_zero f hdeg, LinearMap.zero_apply]
    exact zero_mem _
  have hs : ∀ {X : GlFoam.DrawnDiagram}, X.numCrossings = 0 → ∀ s : X.State,
      X.stateShift N s = 0 := fun h s =>
    Finset.sum_eq_zero fun c _ => (Fin.elim0 (Fin.cast h c))
  rw [component_apply f rfl hdeg]
  have hsingle : (Pi.single ⟨r, rfl⟩ x : F.Chain N ℤ (F.stateDegree r)) ∈
      F.chainPart N ℤ (F.stateDegree r) j := fun s _ => by
    rcases eq_or_ne s ⟨r, rfl⟩ with rfl | hne
    · simpa [hs hF] using hx
    · simp [hne]
  simpa [hs hF'] using f.shifts _ _ _ hsingle ⟨r', hdeg⟩ trivial

variable {K k k' : ℕ} {r : F.State} {r' : F'.State}

/-- Two maps of pieces between circles in the lowest degree with one entry at one pigment have
the same entries at colourings. -/
theorem listMatrix_eq_of_monochrome (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hF : F.numCrossings = 0) (hF' : F'.numCrossings = 0)
    {circle : Fin (F.resolution r).numEdges → Fin k} (hk : IsCircleWeb (F.resolution r) circle)
    {circle' : Fin (F'.resolution r').numEdges → Fin k'}
    (hk' : IsCircleWeb (F'.resolution r') circle')
    {cls : Fin (F.resolution r).numEdges → Fin K} {cls' : Fin (F'.resolution r').numEdges → Fin K}
    (hsurj : Function.Surjective (Sum.elim cls cls'))
    (hcls : ∀ δ δ', (F.resolution r).IsColouring δ → (F'.resolution r').IsColouring δ' →
      SameOuterColours U δ δ' →
      ∃ c : Fin K → Fin N, δ = (fun i => {c (cls i)}) ∧ δ' = fun i => {c (cls' i)})
    (hd : d + ((k : ℤ) + k') * (1 - N) = 2 * (K : ℤ) * (1 - N))
    {f g : GradedChainMap N F F' d} {L M : List (LocalTerm N)}
    {W : Fin L.length → FoamBetween (F.resolution r) (F'.resolution r')}
    {X : Fin M.length → FoamBetween (F.resolution r) (F'.resolution r')}
    (hW : ∀ i, (L.get i).IsRealizedBy U (W i)) (hX : ∀ i, (M.get i).IsRealizedBy U (X i))
    (hf : ∀ v, stateVector N F' r' (f.component r r' v) =
      Matrix.vecMul (stateVector N F r v) (listMatrix L W))
    (hg : ∀ v, stateVector N F' r' (g.component r r' v) =
      Matrix.vecMul (stateVector N F r v) (listMatrix M X))
    {a : Fin N} (hmono : listMatrix L W (monochrome a) (monochrome a) =
      listMatrix M X (monochrome a) (monochrome a))
    {δ : Fin (F.resolution r).numEdges → Finset (Fin N)}
    {δ' : Fin (F'.resolution r').numEdges → Finset (Fin N)}
    (hδ : (F.resolution r).IsColouring δ) (hδ' : (F'.resolution r').IsColouring δ') :
    listMatrix L W δ δ' = listMatrix M X δ δ' := by
  classical
  obtain ⟨ω, hω, hω₀⟩ := (exists_circleVectors (N := N) r hk).1
  obtain ⟨ω', hω', hω'₀⟩ := (exists_circleVectors (N := N) r' hk').2
  have hent : mapEntries (f.component r r' - g.component r r') =
      fun γ γ' => listMatrix L W γ.1 γ'.1 - listMatrix M X γ.1 γ'.1 :=
    mapEntries_eq fun v γ' => by
      rw [LinearMap.sub_apply, map_sub, Pi.sub_apply, stateVector_map, stateVector_map,
        mapEntries_eq_listMatrix hf, mapEntries_eq_listMatrix hg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun γ _ => (mul_sub _ _ _).symm
  have hzero : f.component r r' - g.component r r' = 0 := by
    refine eq_zero_of_classes (d := d) hsurj (fun j x hx => ?_) hω hω₀ hω' hω'₀
      (by linarith) (fun γ γ' hne => ?_) a fun γ γ' hγ hγ' => ?_
    · rw [LinearMap.sub_apply]
      exact sub_mem (component_mem_part hF hF' f _ _ hx) (component_mem_part hF hF' g _ _ hx)
    · rw [hent] at hne
      refine hcls _ _ (Finset.mem_filter.1 γ.2).2 (Finset.mem_filter.1 γ'.2).2 ?_
      by_contra ho
      refine hne (sub_eq_zero.2 ?_)
      rw [by_contra fun q => ho (colours_of_listMatrix_ne_zero hU hUc hW q).2.2,
        by_contra fun q => ho (colours_of_listMatrix_ne_zero hU hUc hX q).2.2]
    · rw [hent]
      refine sub_eq_zero.2 ?_
      rw [hγ, hγ']
      exact hmono
  have h := congrFun (congrFun hent ⟨δ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hδ⟩⟩)
    ⟨δ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hδ'⟩⟩
  rw [hzero, mapEntries_zero] at h
  exact sub_eq_zero.1 h.symm

/-- **Tangles that close to circles are rigid in the lowest degree.** -/
theorem isRigid_of_closure (hN : 0 < N) (hm : D.numCrossings = m)
    (hm' : D'.numCrossings = m) (hF : AgreeOutside F F' U 0) (hsF : SameInside D F U m 0)
    (hsF' : SameInside D' F' U m 0)
    {circle : Fin (F.resolution (orientedState F)).numEdges → Fin k}
    (hk : IsCircleWeb (F.resolution (orientedState F)) circle)
    {circle' : Fin (F'.resolution (orientedState F')).numEdges → Fin k'}
    (hk' : IsCircleWeb (F'.resolution (orientedState F')) circle')
    {cls : Fin (F.resolution (orientedState F)).numEdges → Fin K}
    {cls' : Fin (F'.resolution (orientedState F')).numEdges → Fin K}
    (hsurj : Function.Surjective (Sum.elim cls cls'))
    (hcls : ∀ δ δ', (F.resolution (orientedState F)).IsColouring δ →
      (F'.resolution (orientedState F')).IsColouring δ' → SameOuterColours U δ δ' →
      ∃ c : Fin K → Fin N, δ = (fun i => {c (cls i)}) ∧ δ' = fun i => {c (cls' i)})
    (hfill : ∀ (E E' : GlFoam.DrawnDiagram) (m' : ℕ), AgreeOutside E E' U m' →
      SameInside D E U m m' → SameInside D' E' U m m' →
      ∀ (r : E.State) (r' : E'.State), SameOuter E E' m' r r' →
      ∀ (γ : Fin (E.resolution r).numEdges → Finset (Fin N))
        (γ' : Fin (E'.resolution r').numEdges → Finset (Fin N)),
        (E.resolution r).IsColouring γ → (E'.resolution r').IsColouring γ' →
        SameOuterColours U γ γ' → ∃ δ δ',
          (F.resolution (orientedState F)).IsColouring δ ∧
          (F'.resolution (orientedState F')).IsColouring δ' ∧ SameOuterColours U δ δ' ∧
          SameInnerColours U δ γ ∧ SameInnerColours U δ' γ')
    (hd : d + ((k : ℤ) + k') * (1 - N) = 2 * (K : ℤ) * (1 - N)) :
    IsRigid N D D' U m d := by
  classical
  intro E E' m' hA hs hs' p f g hft hgt hfp hgp
  obtain ⟨-, tf, hf, hft'⟩ := hft
  obtain ⟨-, tg, hg, hgt'⟩ := hgt
  obtain ⟨hU, hUc, -, hEu, hEu', -⟩ := id hA
  obtain ⟨-, -, -, hFu, hFu', -⟩ := id hF
  have z := numCrossings_eq hs hm
  have z' := numCrossings_eq hs' hm'
  have w := numCrossings_eq hsF hm
  have w' := numCrossings_eq hsF' hm'
  -- the maps of the pieces between the closures
  obtain ⟨f₁, hf₁⟩ := hft' F F' 0 hF (sameInside_trans (sameInside_symm hs) hsF)
    (sameInside_trans (sameInside_symm hs') hsF')
  obtain ⟨g₁, hg₁⟩ := hgt' F F' 0 hF (sameInside_trans (sameInside_symm hs) hsF)
    (sameInside_trans (sameInside_symm hs') hsF')
  have ho : SameOuter E E' m' (orientedState E) (orientedState E') := sameOuter_orientedState
  have ho₁ : SameOuter F F' 0 (orientedState F) (orientedState F') := sameOuter_orientedState
  obtain ⟨W₀, hW₀, hf₀⟩ := exists_realisations z z' hf ho
  obtain ⟨X₀, hX₀, hg₀⟩ := exists_realisations z z' hg ho
  obtain ⟨W₁, hW₁, hfW⟩ := exists_realisations w w' hf₁ ho₁
  obtain ⟨X₁, hX₁, hgX⟩ := exists_realisations w w' hg₁ ho₁
  set a : Fin N := ⟨0, hN⟩
  have C₀ : IsPlainContext U (monochrome a) (monochrome a) (monochrome a) (monochrome a) :=
    isContext_resolution hm hm' hA hs hs' hF hsF hsF' ho ho₁
      (isColouring_monochrome (thickness_orientedState hEu) a)
      (isColouring_monochrome (thickness_orientedState hEu') a)
      (isColouring_monochrome (thickness_orientedState hFu) a)
      (isColouring_monochrome (thickness_orientedState hFu') a)
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl)
  obtain ⟨κ₀, hκ₀⟩ := exists_listMatrix_ratio C₀
  have hmono : listMatrix _ W₁ (monochrome a) (monochrome a) =
      listMatrix _ X₁ (monochrome a) (monochrome a) := by
    rw [hκ₀ _ W₀ W₁ hW₀ hW₁, hκ₀ _ X₀ X₁ hX₀ hX₁, ← monochromeValue_eq_listMatrix hEu a hf₀,
      ← monochromeValue_eq_listMatrix hEu a hg₀, hfp hEu a, hgp hEu a]
  -- and so it is in every completion
  have hcomp : ∀ r r', f.component r r' = g.component r r' := by
    intro r r'
    by_cases hr : SameOuter E E' m' r r'
    swap
    · rw [(hf r r').1 hr, (hg r r').1 hr]
    obtain ⟨W, hW, hfr⟩ := exists_realisations z z' hf hr
    obtain ⟨X, hX, hgr⟩ := exists_realisations z z' hg hr
    refine LinearMap.ext fun v => stateVector_injective ?_
    rw [hfr, hgr]
    suffices hM : listMatrix _ W = listMatrix _ X by rw [hM]
    refine Matrix.ext fun γ γ' => ?_
    by_cases hne : (E.resolution r).IsColouring γ ∧ (E'.resolution r').IsColouring γ' ∧
        SameOuterColours U γ γ'
    swap
    · rw [by_contra fun q => hne (colours_of_listMatrix_ne_zero hU hUc.isClosed hW q),
        by_contra fun q => hne (colours_of_listMatrix_ne_zero hU hUc.isClosed hX q)]
    obtain ⟨hγ, hγ', hout⟩ := hne
    obtain ⟨δ, δ', hδ, hδ', hoδ, hin, hin'⟩ :=
      hfill E E' m' hA hs hs' r r' hr γ γ' hγ hγ' hout
    have C : IsPlainContext U δ δ' γ γ' := isContext_resolution hm hm' hF hsF hsF' hA hs hs'
      ho₁ hr hδ hδ' hγ hγ' hin hin' hoδ hout
    obtain ⟨κ, hκ⟩ := exists_listMatrix_ratio C
    rw [hκ _ W₁ W hW₁ hW, hκ _ X₁ X hX₁ hX, listMatrix_eq_of_monochrome hU hUc.isClosed w w' hk hk'
      hsurj hcls hd hW₁ hX₁ hfW hgX hmono hδ hδ']
  refine FoamKom.isHomotopic_of_eq rfl fun i => LinearMap.ext fun x => funext fun r' => ?_
  rw [Window.toFun_apply, Window.toFun_apply]
  exact Finset.sum_congr rfl fun r _ => by rw [hcomp]

end FloerLinks.LocalMaps

end
