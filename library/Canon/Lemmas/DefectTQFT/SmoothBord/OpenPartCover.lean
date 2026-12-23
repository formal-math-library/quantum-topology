/-
Open parts of a complex glued from pieces.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Geometry.Manifold.Stratified.Oriented.DisjointUnion

/-!
# Open parts glued from pieces

## Main results

* `DefectTQFT.StratifiedComplex.IsOpenPart.of_cover`: a manifold covered by open parts is one.
* `DefectTQFT.StratifiedComplex.IsOpenPart.sum`: disjoint open parts.
* `DefectTQFT.StratifiedComplex.isOpenPart_toHalf_iff`: manifolds without boundary read as
  manifolds with boundary.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped Manifold

noncomputable section

universe u v w

namespace DefectTQFT.StratifiedComplex

variable {n c d k : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}

namespace IsOpenPart

section Cover

variable {C : ∀ j, Set (Fin j → ℝ)} {X : Type v} [TopologicalSpace X] {S : Stratification C d X}
  {l : X → Σ i, L i} {f : X → P.Space}

/-- A manifold covered by open parts is an open part. -/
theorem of_cover {ι : Type*} {E : ι → Type v} [∀ b, TopologicalSpace (E b)]
    {T : ∀ b, Stratification C d (E b)} {g : ∀ b, E b → X} (hf : IsOpenEmbedding f)
    (hcov : ∀ x, ∃ b p, g b p = x) (hiso : ∀ b p, (T b).IsOrientedIsoAt S (g b) p)
    (h : ∀ b, P.IsOpenPart (T b) (l ∘ g b) (f ∘ g b)) : P.IsOpenPart S l f where
  isOpenEmbedding := hf
  labelAt_eq x := by
    obtain ⟨b, p, rfl⟩ := hcov x
    exact (h b).labelAt_eq p
  mem_stratum x := by
    obtain ⟨b, p, rfl⟩ := hcov x
    exact ((h b).mem_stratum p).imp fun j hj =>
      ⟨hj.1, (Stratification.mem_stratum_iff (hiso b p).2.1.self_of_nhds j).2 hj.2⟩
  isOriented he := isOriented_of_isIsoAt le_rfl he fun x _ => by
    obtain ⟨b, p, rfl⟩ := hcov x
    obtain ⟨φ, hφ, -, hright, -⟩ := (hiso b p).exists_inverse
    exact ⟨E b, _, _, f ∘ g b, φ, fun _ => (h b).isOriented, hφ.1, hright.mono fun y hy =>
      congrArg f hy⟩
  isOriented_stratum {j e} he := isOriented_of_isIsoAt smoothGroupoid_le_degreeGroupoid he
    fun x _ => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨b, p, rfl⟩ := hcov x
      obtain ⟨φ, hφ, -, hright, -⟩ := (hiso b p).exists_inverse
      obtain ⟨ψ, hψ, hψi⟩ := hφ.2.2 j hx
      refine ⟨_, _, _, _, ψ, fun _ => (h b).isOriented_stratum, hψi, ?_⟩
      filter_upwards [hψ, continuous_subtype_val.continuousAt.eventually hright] with y hy hy'
      exact congrArg f ((congrArg (g b) hy).trans hy')

end Cover

section Sum

variable {C : ∀ j, Set (Fin j → ℝ)} {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Stratification C d X} {S' : Stratification C d Y} {l : X → Σ i, L i} {l' : Y → Σ i, L i}
  {f : X → P.Space} {f' : Y → P.Space}

/-- Disjoint open parts side by side. -/
theorem sum (h : P.IsOpenPart S l f) (h' : P.IsOpenPart S' l' f') (hd : ∀ x y, f x ≠ f' y) :
    P.IsOpenPart (S.sum S') (Sum.elim l l') (Sum.elim f f') :=
  .of_cover (T := Stratification.summand S S') (g := Stratification.summandIncl X Y)
    (h.isOpenEmbedding.sumElim h'.isOpenEmbedding
      (h.isOpenEmbedding.injective.sumElim h'.isOpenEmbedding.injective hd))
    (fun x => Stratification.exists_mem_range_summandIncl x)
    (fun
      | false, x => Stratification.isOrientedIsoAt_inl x
      | true, x => Stratification.isOrientedIsoAt_inr x)
    fun
      | false => h
      | true => h'

end Sum

end IsOpenPart

section Half

variable {Z : Type*} [TopologicalSpace Z] {f : Z → P.Space}

/-- Charts followed by a change of models that keeps the orientation are oriented. -/
theorem isOriented_of_mem_push {C C' : Set (Fin k → ℝ)} {G : StructureGroupoid (SignedModel C)}
    {G' : StructureGroupoid (SignedModel C')} [ClosedUnderRestriction G']
    (hG' : G' ≤ degreeGroupoid C') {a : MaximalAtlas G Z}
    {τ : OpenPartialHomeomorph (SignedModel C) (SignedModel C')} (hτ : τ.source = univ)
    (hG : ∀ σ ∈ G, τ.symm ≫ₕ (σ ≫ₕ τ) ∈ G') (hd : ∀ q ∈ τ.target, IsDegreeChangeAt 1 τ.symm q)
    (ha : ∀ e ∈ a.charts, P.IsOriented f e) {e : OpenPartialHomeomorph Z (SignedModel C')}
    (he : e ∈ (a.push τ hτ hG).charts) : P.IsOriented f e := by
  have hs (p : SignedModel C) : p ∈ τ.source := hτ ▸ mem_univ p
  refine .of_compatible fun z _ => ?_
  obtain ⟨c, hc, hz⟩ := a.exists_mem_source z
  exact ⟨c ≫ₕ τ, ⟨hz, hs _⟩, fun {s} hsk hT w hw hws hi => exists_hasLocalDegree_of_change hw
    (hd _ (τ.map_source (hs (c w)))) (Eventually.of_forall fun y => (τ.left_inv (hs (c y))).symm) hi
    (ha c hc hsk hT w hw.1 hws), hG' ((a.push τ hτ hG).compatible e he _
      (a.trans_mem_push τ hτ hG hc))⟩

/-- A chart is oriented if it is followed by a change of models that keeps the orientation. -/
theorem isOriented_of_trans {C C' : Set (Fin k → ℝ)} {e : OpenPartialHomeomorph Z (SignedModel C)}
    {τ : OpenPartialHomeomorph (SignedModel C) (SignedModel C')} (hτ : τ.source = univ)
    (hd : ∀ p, IsDegreeChangeAt 1 τ p) (h : P.IsOriented f (e ≫ₕ τ)) : P.IsOriented f e :=
  fun {_} hs hT w hw hws hi => exists_hasLocalDegree_of_change hw (hd _)
    (Eventually.of_forall fun _ => rfl) hi (h hs hT w ⟨hw, hτ ▸ mem_univ (e w)⟩ hws)

end Half

/-- A manifold without boundary is an open part exactly when it is one as a manifold with
boundary. -/
theorem isOpenPart_toHalf_iff {X : Type v} [TopologicalSpace X] {S : Stratification fullSpace d X}
    {l : X → Σ i, L i} {f : X → P.Space} : P.IsOpenPart S.toHalf l f ↔ P.IsOpenPart S l f := by
  have hs := interiorChange_source
  have hD := Stratification.toHalf_mem_degreeGroupoid
  have hG := Stratification.toHalf_mem_smoothGroupoid
  have h1 (j : ℕ) (p) := (isSmoothChangeAt_interiorChange j p).isDegreeChangeAt
  have h2 (j : ℕ) (q) (hq) := (isSmoothChangeAt_interiorChange_symm j q hq).isDegreeChangeAt
  refine ⟨fun h => ⟨h.1, h.2, h.3, fun he => ?_, fun {j _} he => ?_⟩, fun h => ⟨h.1, h.2, h.3, ?_,
    fun {j _} => ?_⟩⟩
  · exact isOriented_of_trans (hs d) (h1 d) (h.isOriented
      (MaximalAtlas.trans_mem_push _ _ (hs d) (hD d) he))
  · exact isOriented_of_trans (hs j) (h1 j) (h.isOriented_stratum
      (MaximalAtlas.trans_mem_push _ _ (hs j) (hG j) he))
  · exact isOriented_of_mem_push le_rfl (hs d) (hD d) (h2 d) fun _ => h.isOriented
  · exact isOriented_of_mem_push smoothGroupoid_le_degreeGroupoid (hs j) (hG j) (h2 j)
      fun _ => h.isOriented_stratum

end DefectTQFT.StratifiedComplex
