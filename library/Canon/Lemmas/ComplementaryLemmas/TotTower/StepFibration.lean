/-
The restriction maps between neighbouring stages of the tower of total spaces are fibrations.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.Obstruction
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.SimplexBoundary
import Canon.Topology.Category.DeltaGenerated.Quillen.Cube

/-!
# The steps of the tower of total spaces are fibrations

A homotopy of families of maps `Δᵏ → Yᵏ`, `k < s`, lifts to a homotopy of families for `k ≤ s`: the
homotopy of the maps `∂Δˢ → Yˢ` extends to the simplex.

## Main results

* `ComplementaryLemmas.exists_extension_simplex`: homotopies on the boundary of a simplex extend.
* `ComplementaryLemmas.TotFamily.isSerreFibration_restrict`: restricting a family to one level less is a
  Serre fibration.
-/

universe u

open CategoryTheory Topology
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- A family of homotopies of maps on the boundary of a simplex extends to the simplex, from a given
family of maps on the simplex. -/
theorem exists_extension_simplex {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] {m : ℕ}
    (f : C(P × stdSimplex ℝ (Fin (m + 1)), Z)) (h : C((P × SimplexBoundary m) × I, Z))
    (h₀ : ∀ c z, h ((c, z), 0) = f (c, z.1)) :
    ∃ K : C((P × stdSimplex ℝ (Fin (m + 1))) × I, Z), (∀ x, K (x, 0) = f x) ∧
      ∀ c (z : SimplexBoundary m) t, K ((c, z.1), t) = h ((c, z), t) := by
  let A : Set (P × stdSimplex ℝ (Fin (m + 1))) := fun x => ∃ i, x.2 i = 0
  have hA : Cofibred A := by
    convert (cofibred_empty (X := P)).prod
      (FurtherNotions.WeightFiltration.cofibred_simplexBoundary (s := m)) using 1
    exact Set.ext fun x =>
      ⟨fun h => Or.inl ⟨trivial, h⟩, fun h => h.elim And.right fun h => h.1.elim⟩
  obtain ⟨K, hK0, hKA, -⟩ := hA.exists_extension f
    ⟨fun q => h ((q.1.1.1, ⟨q.1.1.2, q.1.2⟩), q.2), h.continuous.comp
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _)).prodMk
          continuous_snd)⟩ (fun x => h₀ x.1.1 ⟨x.1.2, x.2⟩)
  exact ⟨K, hK0, fun c z t => hKA ⟨(c, z.1), z.2⟩ t⟩

namespace TotFamily

variable {Y : CosimplicialObject TopCat.{u}} {s : ℕ}

/-- The extension of a family by a map on the next simplex depends continuously on both. -/
theorem continuous_extend {P : Type*} [TopologicalSpace P] {f : P → TotFamily Y (s + 1 : ℕ)}
    {e : P → C(stdSimplex ℝ (Fin (s + 1 + 1)), Y.obj ⦋s + 1⦌)} (hf : Continuous f)
    (he : Continuous e) (h : ∀ p i w, e p (stdSimplex.map (Fin.succAbove i) w) =
      (Y.δ i).hom ((f p).last w)) :
    Continuous fun p => (f p).extend (e p) (h p) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  obtain ⟨k, hk⟩ := k
  rcases (Nat.lt_succ_iff.1 (Nat.cast_lt.1 hk)).eq_or_lt with rfl | h'
  · exact he.congr fun p => ((f p).extendMap_last (e p)).symm
  · exact ((continuous_apply (A := fun k : {k : ℕ // (k : ℕ∞) < (s + 1 : ℕ)} =>
      C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌)) ⟨k, Nat.cast_lt.2 h'⟩).comp
        (continuous_subtype_val.comp hf)).congr fun p => ((f p).extendMap_of_lt (e p) h').symm

/-- Restricting a family to one level less has the homotopy lifting property. -/
theorem exists_lift_restrict {P : Type*} [TopologicalSpace P] (g : C(P, TotFamily Y (s + 1 : ℕ)))
    (H : C(P × I, TotFamily Y (s : ℕ)))
    (h : ∀ c, H (c, 0) = restrict (Nat.cast_le.2 s.le_succ) (g c)) :
    ∃ G : C(P × I, TotFamily Y (s + 1 : ℕ)), (∀ c, G (c, 0) = g c) ∧
      (restrict (Nat.cast_le.2 s.le_succ)).comp G = H := by
  obtain _ | s := s
  · exact ⟨g.comp ⟨Prod.fst, continuous_fst⟩, fun _ => rfl, ContinuousMap.ext fun _ =>
      Subtype.ext (funext fun k => absurd k.2 (by simp))⟩
  · have : CompactSpace (SimplexBoundary (s + 1)) := isCompact_iff_compactSpace.1
      (FurtherNotions.WeightFiltration.cofibred_simplexBoundary (s := s + 1)).isClosed.isCompact
    obtain ⟨K, hK0, hKA⟩ := exists_extension_simplex
      ⟨fun x => (g x.1).last x.2, continuous_eval.comp (((continuous_last (Y := Y)).comp
        (g.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
      ⟨fun q => obstruction (H (q.1.1, q.2)) q.1.2, continuous_eval.comp
        ((obstruction.continuous.comp (H.continuous.comp ((continuous_fst.comp
          continuous_fst).prodMk continuous_snd))).prodMk (continuous_snd.comp continuous_fst))⟩ (by
      rintro c ⟨z, i, hi⟩
      obtain ⟨w, rfl⟩ : ∃ w, stdSimplex.map i.succAbove w = z :=
        ⟨_, map_succAbove_removeCoordinate i z hi⟩
      refine (congrArg (fun f => obstruction f ⟨_, i, hi⟩) (h c)).trans
        ((obstruction_face _ i w).trans ?_)
      exact ((g c).2 s (Nat.cast_lt.2 (s + 1).lt_succ_self) i w).symm)
    let e : C(P × I, C(stdSimplex ℝ (Fin (s + 1 + 1)), Y.obj ⦋s + 1⦌)) :=
      ContinuousMap.curry ⟨fun x => K ((x.1.1, x.2), x.1.2), by fun_prop⟩
    refine ⟨⟨fun q => (H q).extend (e q) fun i w => ?_,
      continuous_extend H.continuous e.continuous _⟩, fun c => ?_, ?_⟩
    · exact (hKA q.1 ⟨stdSimplex.map i.succAbove w, i, map_succAbove_self i w⟩ q.2).trans
        (obstruction_face _ i w)
    · refine Subtype.ext (funext fun ⟨k, hk⟩ => ?_)
      rcases (Nat.lt_succ_iff.1 (Nat.cast_lt.1 hk)).eq_or_lt with rfl | h'
      · exact ((H (c, 0)).extendMap_last _).trans (ContinuousMap.ext fun z => hK0 (c, z))
      · exact ((H (c, 0)).extendMap_of_lt _ h').trans
          (congrArg (fun f : TotFamily Y (s + 1 : ℕ) => f.1 ⟨k, Nat.cast_lt.2 h'⟩) (h c))
    · exact ContinuousMap.ext fun q => Subtype.ext (funext fun k =>
        (H q).extendMap_of_lt _ (Nat.cast_lt.1 k.2))

/-- Restricting a family to one level less is a Serre fibration. -/
theorem isSerreFibration_restrict {L M : ℕ∞} (h : L ≤ M) (hL : L = (s : ℕ)) (hM : M = (s + 1 : ℕ)) :
    DeltaGeneratedQuillen.IsSerreFibration (restrict (Y := Y) h) := by
  subst hL hM
  exact fun _ g H hH => exists_lift_restrict g H hH

end TotFamily

end ComplementaryLemmas
