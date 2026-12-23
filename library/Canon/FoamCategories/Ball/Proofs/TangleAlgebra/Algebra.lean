/-
Tangle maps compose and are tangle maps in larger discs.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsInputs
import Canon.FoamCategories.Ball.Proofs.TangleAlgebra.EnlargedTerms
import Canon.Lemmas.FloerLinks.TangleMaps.Composite

/-!
# The algebra of tangle maps

A tangle map in a disc, with the pieces put in a larger disc with standard walls, is a tangle map
there: completions in the larger disc are completions in the smaller.  With composites this gives
the algebra that local maps of columns need.

## Main definitions

* `FloerLinks.TangleMaps.enlargedTerms`: the pieces of the choices inside the larger disc.

## Main results

* `FloerLinks.TangleMaps.IsTangleMap.enlarge`: **tangle maps stay tangle maps in larger discs.**
* `FloerLinks.LocalMaps.hasTangleAlgebra`: tangle maps compose and enlarge.
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' E E' : DrawnDiagram} {U U' : Set (ℝ × ℝ)} {m m' n b : ℕ} {d : ℤ}

open Classical in
/-- The pieces in the larger disc: none unless the choices agree at the first `b` crossings. -/
def enlargedTerms (D D' : DrawnDiagram) (U' U : Set (ℝ × ℝ)) (m b : ℕ)
    (tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) (s s' : ℕ → ℕ) : List (LocalTerm N) :=
  if h : (∀ i < b, s i = s' i) ∧ (∃ r, innerState D m r = s) ∧ ∃ r', innerState D' m r' = s' then
    (tf (fun i => s (b + i)) fun i => s' (b + i)).map
      (enlargedTerm U' U (D.resolution h.2.1.choose) (D'.resolution h.2.2.choose))
  else []

/-- Pieces in the smaller disc make the same map as their enlargements in the larger. -/
theorem isLocalMapWith_enlargedTerms {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (hsub : U' ⊆ U) (hm : m + b = m') (hD : AgreeOutside D D' U m)
    (hD' : AgreeOutside D D' U' m') (hE : AgreeOutside E E' U n) (hs : SameInside D E U m n)
    (hs' : SameInside D' E' U m n) {f : GradedChainMap N E E' d}
    (hf : IsLocalMapWith U' (n + b) tf f) :
    IsLocalMapWith U n (enlargedTerms D D' U' U m b tf) f := by
  classical
  have hE' : AgreeOutside E E' U' (n + b) := agreeOutside_shrink hsub hm hD' hE hs hs'
  obtain ⟨hU, -, hne, hDu, hD'u, hDf, hD'f, -, -⟩ := hD
  obtain ⟨hU', hU'c, hne', -, -, hDg, hD'g, -, -⟩ := hD'
  obtain ⟨-, -, -, hEu, hE'u, hEf, hE'f, -, -⟩ := hE
  obtain ⟨-, -, -, -, -, hEg, hE'g, -, -⟩ := id hE'
  intro r r'
  obtain ⟨r₀, hr₀⟩ := exists_state_eq hDu hEu hs r
  obtain ⟨r₀', hr₀'⟩ := exists_state_eq hD'u hE'u hs' r'
  have hiff : SameOuter E E' (n + b) r r' ↔
      SameOuter E E' n r r' ∧ ∀ i < b, innerState E n r i = innerState E' n r' i :=
    sameOuter_add_iff hEg.1 hE'g.1 r r'
  refine ⟨fun hno => (hf r r').1 fun h => hno (hiff.1 h).1, fun hrr => ?_⟩
  by_cases hb : ∀ i < b, innerState E n r i = innerState E' n r' i
  swap
  · have hnil : enlargedTerms D D' U' U m b tf (innerState E n r) (innerState E' n r') = [] :=
      dif_neg fun h => hb h.1
    rw [hnil]
    exact ⟨fun k => k.elim0, fun k => k.elim0,
      by rw [(hf r r').1 fun h => hb (hiff.1 h).2]; simp⟩
  have hh : (∀ i < b, innerState E n r i = innerState E' n r' i) ∧
      (∃ q, innerState D m q = innerState E n r) ∧ ∃ q, innerState D' m q = innerState E' n r' :=
    ⟨hb, ⟨r₀, hr₀⟩, ⟨r₀', hr₀'⟩⟩
  have hterms : enlargedTerms D D' U' U m b tf (innerState E n r) (innerState E' n r') =
      (tf (innerState E (n + b) r) (innerState E' (n + b) r')).map
        (enlargedTerm U' U (D.resolution hh.2.1.choose) (D'.resolution hh.2.2.choose)) := by
    rw [innerState_add, innerState_add]
    exact dif_pos hh
  rw [hterms]
  set q := hh.2.1.choose with hq
  set q' := hh.2.2.choose with hq'
  obtain ⟨W, hW, hsum⟩ := (hf r r').2 (hiff.2 ⟨hrr, hb⟩)
  generalize tf (innerState E (n + b) r) (innerState E' (n + b) r') = L at W hW hsum ⊢
  have hcl : ∀ {F : DrawnDiagram}, FitsDisc F U' (n + b) → ∀ s,
      IsClearOutside U' (F.resolution s) := fun hF s =>
    isClearOutside_resolution hU'.convex hne' hF (hasClearSegments_of_strictConvex hU' hF) s
  have hreal : ∀ k : Fin L.length, ∃ V : FoamBetween (E.resolution r) (E'.resolution r'),
      (enlargedTerm U' U (D.resolution q) (D'.resolution q') (L.get k)).IsRealizedBy U V ∧
        StateSpace.foamMap N ℤ V = StateSpace.foamMap N ℤ (W k) := fun k =>
    (fun ⟨V, hV, hVW, _⟩ => ⟨V, hV, hVW⟩) <|
      exists_isRealizedBy_enlargedTerm hU hU' hU'c.isClosed hsub
      (isArcEnd_resolution hU hne hEf r) (isArcEnd_resolution hU' hne' hEg r)
      (isArcEnd_resolution hU' hne' hE'g r') (hcl hEg r) (hcl hE'g r')
      (isClearOutside_resolution hU'.convex hne' hDg (hasClearSegments_of_strictConvex hU' hDg) q)
      (isClearOutside_resolution hU'.convex hne' hD'g
        (hasClearSegments_of_strictConvex hU' hD'g) q')
      (innerSegments_resolution_congr hU.convex hne hDu hEu hs hDf hEf q r
        fun i => congrFun hh.2.1.choose_spec i).symm
      (innerSegments_resolution_congr hU.convex hne hD'u hE'u hs' hD'f hE'f q' r'
        fun i => congrFun hh.2.2.choose_spec i).symm
      (outerSegments_resolution_congr hE' r r' (hiff.2 ⟨hrr, hb⟩)) (hW k)
  choose V hV hVW using hreal
  have hlen : (L.map (enlargedTerm U' U (D.resolution q) (D'.resolution q'))).length = L.length :=
    List.length_map _
  have hget : ∀ j, (L.map (enlargedTerm U' U (D.resolution q) (D'.resolution q'))).get j =
      enlargedTerm U' U (D.resolution q) (D'.resolution q') (L.get (Fin.cast hlen j)) := fun j =>
    List.getElem_map _
  refine ⟨fun j => V (Fin.cast hlen j), fun j => by rw [hget]; exact hV _, ?_⟩
  rw [hsum]
  refine (Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_).symm
  rw [hget, enlargedTerm_coeff, hVW]
  rfl

/-- **A tangle map in a disc is one in every larger disc.** -/
theorem IsTangleMap.enlarge {f : GradedChainMap N D D' d} (hsub : U' ⊆ U) (hm : m ≤ m')
    (hD : AgreeOutside D D' U m) (hf : IsTangleMap U' m' f) : IsTangleMap U m f := by
  obtain ⟨b, rfl⟩ : ∃ b, m + b = m' := ⟨m' - m, by omega⟩
  obtain ⟨hD', tf, hlf, htf⟩ := hf
  refine ⟨hD, enlargedTerms D D' U' U m b tf, ?_, fun E E' n hE hs hs' => ?_⟩
  · exact isLocalMapWith_enlargedTerms hsub rfl hD hD' hD
      ⟨rfl, rfl, fun c c' _ e => by
        rw [Fin.ext (Nat.add_right_cancel e)]
        exact ⟨rfl, rfl, rfl, rfl⟩⟩
      ⟨rfl, rfl, fun c c' _ e => by
        rw [Fin.ext (Nat.add_right_cancel e)]
        exact ⟨rfl, rfl, rfl, rfl⟩⟩
      hlf
  · obtain ⟨F, hF⟩ := htf E E' (n + b) (agreeOutside_shrink hsub rfl hD' hE hs hs')
      (sameInside_shrink hsub rfl hs) (sameInside_shrink hsub rfl hs')
    exact ⟨F, isLocalMapWith_enlargedTerms hsub rfl hD hD' hE hs hs' hF⟩

end FloerLinks.TangleMaps

namespace FloerLinks.LocalMaps

/-- **Tangle maps compose and are tangle maps in larger discs.** -/
theorem hasTangleAlgebra (N : ℕ) : HasTangleAlgebra N where
  compose := fun hrim hf hg => hf.compose hg hrim
  enlarge := fun hsub hm hD hf => hf.enlarge hsub hm hD

end FloerLinks.LocalMaps

end
