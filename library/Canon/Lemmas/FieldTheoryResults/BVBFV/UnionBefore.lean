/-
A piece followed by the empty manifold.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedInterval

/-!
# A piece before nothing

A manifold is also the gluing of itself with the empty manifold behind it.  Every compatible
identification is then the identity on the first component.

## Main results

* `FieldTheoryResults.BVBFV.UnionModel.gluingEmpty`: this gluing.
* `FieldTheoryResults.BVBFV.UnionModel.identificationMatrix_before`
* `FieldTheoryResults.BVBFV.UnionModel.isCompositeSeamPairing_firstMap`
-/

open scoped Manifold ContDiff
open Module Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.UnionModel

open _root_.BVBFV _root_.BVBFV.EmptyModel EmptyPieceModel EmptyStateModel

variable (P : PolarisedManifold 0)

/-- A map from nothing is an embedding. -/
theorem isEmbedding_nothing {X : Type} [TopologicalSpace X] (f : (emptyPiece 0).N → X) :
    Topology.IsEmbedding f :=
  @Topology.IsEmbedding.of_subsingleton _ _ _ _ (inferInstanceAs (Subsingleton Empty)) _

/-- A manifold before nothing is cut along nothing. -/
theorem isCutAlong_before :
    IsCutAlong (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) (𝓡 0)
      (fun s : (emptyPiece 0).N => ((s : Empty).elim : P.M))
      (Sum.elim id (fun x : (emptyPiece 0).M => (x : Empty).elim))
      (Sum.inl ∘ P.incl ∘ fun s : (emptyPiece 0).N => (s : Empty).elim)
      (Sum.inr ∘ (emptyPiece 0).incl ∘ fun s : (emptyPiece 0).N => (s : Empty).elim) := by
  have hc : ContMDiff (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) ∞
      (Sum.elim (id : P.M → P.M) (fun x : (emptyPiece 0).M => (x : Empty).elim)) :=
    ContMDiff.sumElim contMDiff_id (fun x => (x : Empty).elim)
  refine ⟨by simp, ⟨fun s => (s : Empty).elim, isEmbedding_nothing _, fun s => (s : Empty).elim,
      fun x hx => (hx.choose : Empty).elim⟩,
    ⟨fun s => (s : Empty).elim, isEmbedding_nothing _, fun s => (s : Empty).elim⟩,
    ⟨fun s => (s : Empty).elim, isEmbedding_nothing _, fun s => (s : Empty).elim⟩,
    disjoint_iff_inf_le.2 fun x hx => (hx.1.choose : Empty).elim,
    ⟨hc, hc.continuous.isProperMap, fun x => ⟨Sum.inl x, rfl⟩, ?_⟩,
    ⟨funext fun s => (s : Empty).elim, funext fun s => (s : Empty).elim,
      (eq_empty_of_forall_notMem fun x hx => (hx.choose : Empty).elim).trans
        (eq_empty_of_forall_notMem fun x hx => (hx.elim (fun h => (h.choose : Empty).elim)
          fun h => (h.choose : Empty).elim : False)).symm, ?_⟩, ?_⟩
  · rintro (x | x)
    · rw [← mfderiv_comp_inl _ x, Sum.elim_comp_inl, mfderiv_id]
      exact Function.bijective_id
    · exact (x : Empty).elim
  · rintro (s | s) - (t | t) - h
    all_goals first | exact (s : Empty).elim | exact (t : Empty).elim | exact congrArg _ h
  · rw [ModelWithCorners.boundary_disjointUnion]
    ext (x | x)
    · simp only [mem_preimage, mem_union, Sum.elim_inl, id_eq]
      refine ⟨fun h => Or.inl ?_, fun h => ?_⟩
      · simpa using h
      · exact h.elim (fun h => by simpa using h)
          (fun h => (h.elim (fun h => (h.choose : Empty).elim) fun h => (h.choose : Empty).elim))
    · exact (x : Empty).elim

/-- A polarised manifold is the gluing of itself to the empty one along nothing. -/
def gluingEmpty : BoundaryGluing P (emptyPiece 0) P where
  S := (emptyPiece 0).N
  topS := (emptyPiece 0).topN
  chartedS := (emptyPiece 0).chartedN
  smoothS := (emptyPiece 0).smoothN
  t2S := (emptyPiece 0).t2N
  compactS := (emptyPiece 0).compactN
  seamOrientation := noPoints 0
  seam₁ := fun s => (s : Empty).elim
  seam₁_spec := ⟨fun s => (s : Empty).elim, isEmbedding_nothing _, fun s => (s : Empty).elim,
    (eq_empty_of_forall_notMem fun _ hx => (hx.choose : Empty).elim : range _ = ∅) ▸ isClopen_empty,
    fun _ hx => (hx.choose : Empty).elim⟩
  seam₂ := fun s => (s : Empty).elim
  seam₂_spec := ⟨fun s => (s : Empty).elim, isEmbedding_nothing _, fun s => (s : Empty).elim,
    (eq_empty_of_forall_notMem fun _ hx => (hx.choose : Empty).elim : range _ = ∅) ▸ isClopen_empty,
    fun _ hx => (hx.choose : Empty).elim⟩
  seam := fun s => (s : Empty).elim
  fold := Sum.elim id (fun x => (x : Empty).elim)
  isCutAlong := isCutAlong_before P
  preserves_fold := (Orientation.preserves_sum_iff _ _ _ _).2
    ⟨fun x => Orientation.preservesAt_id _ x, fun x => (x : Empty).elim⟩
  outer := Sum.inl
  outer_spec := ⟨ContMDiff.inl, Sum.inl_injective, by
      ext (x | x)
      · exact ⟨fun _ => Or.inl ⟨x, fun h => (h.choose : Empty).elim, rfl⟩, fun _ => ⟨x, rfl⟩⟩
      · exact (x : Empty).elim,
    fun _ => rfl, by
      ext x
      exact ⟨fun h => Or.inl ⟨x, h, rfl⟩, fun h =>
        h.elim (fun h' => Sum.inl.inj h'.choose_spec.2 ▸ h'.choose_spec.1)
          fun h' => absurd h'.choose_spec.2 Sum.inr_ne_inl⟩⟩

instance : IsEmpty (gluingEmpty P).S :=
  inferInstanceAs (IsEmpty Empty)

/-- The residual fields of the union as those of the piece and of nothing. -/
def beforeMap (g : ℤ) : ResidualFields P g →ₗ[ℝ] PairResidual P (emptyPiece 0) g :=
  LinearMap.inl ℝ _ _

/-- Pulling back along the identity. -/
theorem pullback_first {q : ℕ}
    (α : (x : P.M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.pullback (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) ((gluingEmpty P).fold ∘ Sum.inl) α = α :=
  Manifold.pullback_id α

/-- **The union with nothing behind is compatibly identified with the piece.** -/
theorem isCompatibleIdentification_before
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} :
    IsCompatibleIdentification (gluingEmpty P) b 0 b (beforeMap P) := by
  refine ⟨fun g h v w => by simp [pairForm, beforeMap], fun g v hv => ⟨hv, rfl⟩,
    fun g v hv => ⟨hv, rfl⟩, fun p α α₁ h => ⟨?_, fun h₀ => ⟨α, 0, (h.symm.trans h₀),
      funext fun x => (x : Empty).elim, @Subsingleton.elim _ (subsingleton_empty p).1 _ _, rfl⟩⟩,
    fun q β β₂ _ => ⟨@Subsingleton.elim _ (subsingleton_empty q).2 _ _,
      fun _ => ⟨β, β, funext fun x => (x : Empty).elim, (pullback_first P _).symm, ?_, rfl⟩⟩⟩
  · rw [show α₁ = α from Subtype.ext (Subtype.ext (h.trans (pullback_first P _)))]
    exact Pi.single_eq_same _ _
  · exact Pi.single_eq_same _ _

variable {P} {gf : GaugeFixing P} (c : ResidualBases gf)
  {b₁ b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields (emptyPiece 0) g →ₗ[ℝ] ResidualFields (emptyPiece 0) h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P (emptyPiece 0) g}

/-- **Every compatible identification sends a coordinate of the union to that of the piece**, in
any bases of the piece. -/
theorem identificationMatrix_before_repr
    (h : IsCompatibleIdentification (gluingEmpty P) b₁ b₂ b Φ) {gf₁ : GaugeFixing P}
    {gf₂ : GaugeFixing (emptyPiece 0)} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
    (inA : Bool) (p : Fin (0 + 2)) (j : Fin (c.rank p)) (j' : Fin (c₁.rank p)) :
    identificationMatrix c₁ c₂ c Unit Φ (inA, (), ⟨p, j⟩) (inA, (), Sum.inl ⟨p, j'⟩) =
      bif inA then (c₁.basisA p).repr (c.basisA p j) j'
      else (c₁.basisB p).repr (c.basisB p j) j' := by
  obtain ⟨-, -, -, hA, hB⟩ := h
  cases inA
  · have e : componentB P (0 + 1 - (p : ℕ))
        (Φ _ (residualB P (0 + 1 - (p : ℕ)) (c.basisB p j))).1 = c.basisB p j := by
      obtain ⟨β, hβ⟩ := classB_surjective P _ (c.basisB p j)
      rw [← hβ]
      obtain ⟨β', β₁, -, h₂, e₂, e'⟩ := (hB _ β 0 (funext fun x => (x : Empty).elim)).2
        (funext fun x => (x : Empty).elim)
      rw [e₂, show β₁ = β' from Subtype.ext (Subtype.ext (h₂.trans (pullback_first P _))), e']
    refine (dif_pos ⟨rfl, rfl⟩).trans ?_
    rw [e, Fin.cast_eq_self]
    rfl
  · have e : componentA P p (Φ _ (residualA P p (c.basisA p j))).1 = c.basisA p j := by
      obtain ⟨α, hα⟩ := classA_surjective P _ (c.basisA p j)
      rw [← hα]
      exact (hA _ α α (pullback_first P _).symm).1
    refine (dif_pos ⟨rfl, rfl⟩).trans ?_
    rw [e, Fin.cast_eq_self]
    rfl

/-- In the same bases the entries on the diagonal are one. -/
theorem identificationMatrix_before (h : IsCompatibleIdentification (gluingEmpty P) b₁ b₂ b Φ)
    (inA : Bool) (r : c.gaugeData.Res) :
    identificationMatrix c emptyBases c Unit Φ (inA, (), r) (inA, (), Sum.inl r) = 1 := by
  obtain ⟨p, j⟩ := r
  refine (identificationMatrix_before_repr c h c emptyBases inA p j j).trans ?_
  cases inA <;> simp

variable (c₀ : ResidualBases gf)

/-- A variable of the union as one of the piece. -/
def onFirst : (gluedVariables c₀ emptyBases (gluingEmpty P) Unit).Point →
    Option (c₀.gaugeData.variables Unit).Point
  | ⟨Sum.inl (_, _, Sum.inr r), _⟩ => isEmptyElim r
  | ⟨Sum.inl (b, i, Sum.inl r), v⟩ => some ⟨Sum.inl (b, i, r), v⟩
  | ⟨Sum.inr a, α⟩ => some ⟨Sum.inr a, α⟩

/-- The zero field on nothing in place of a field. -/
def onNothingBehind : (gluedVariables c₀ emptyBases (gluingEmpty P) Unit).Point →
    Option (emptyBases.gaugeData.variables Unit).Point
  | ⟨Sum.inl (_, _, Sum.inr r), _⟩ => isEmptyElim r
  | ⟨Sum.inl (_, _, Sum.inl _), _⟩ => none
  | ⟨Sum.inr a, _⟩ => some ⟨Sum.inr a, (0 : sideForms 0 (emptyPiece 0).N
      (bif a.1 then (emptyPiece 0).aPart else (emptyPiece 0).aPartᶜ) a.2.2)⟩

/-- The relabelling to the piece. -/
def firstMap : GradedMap (gluedVariables c₀ emptyBases (gluingEmpty P) Unit)
    (c₀.gaugeData.variables Unit) 0 where
  components
    | Sum.inl (_, _, Sum.inr r) => isEmptyElim r
    | Sum.inl (b, i, Sum.inl r) => [⟨Sum.inl (b, i, r), LinearMap.id (R := ℝ) (M := ℝ)⟩]
    | Sum.inr a => [⟨Sum.inr a, LinearMap.id (R := ℝ)
        (M := sideForms 0 P.N (bif a.1 then P.aPart else P.aPartᶜ) a.2.2)⟩]
  degree_eq
    | Sum.inl (_, _, Sum.inr r), _, _ => isEmptyElim r
    | Sum.inl (b, i, Sum.inl r), _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm
    | Sum.inr a, _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

/-- The relabelling to nothing. -/
def behindMap : GradedMap (gluedVariables c₀ emptyBases (gluingEmpty P) Unit)
    (emptyBases.gaugeData.variables Unit) 0 where
  components
    | Sum.inl (_, _, Sum.inr r) => isEmptyElim r
    | Sum.inl (_, _, Sum.inl _) => []
    | Sum.inr a => [⟨Sum.inr a,
        (0 : sideForms 0 P.N (bif a.1 then P.aPart else P.aPartᶜ) a.2.2 →ₗ[ℝ]
        sideForms 0 (emptyPiece 0).N
          (bif a.1 then (emptyPiece 0).aPart else (emptyPiece 0).aPartᶜ) a.2.2)⟩]
  degree_eq
    | Sum.inl (_, _, Sum.inr r), _, _ => isEmptyElim r
    | Sum.inl (_, _, Sum.inl _), _, h => absurd h List.not_mem_nil
    | Sum.inr a, _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

/-- **Paired along nothing with the constant one behind a functional is itself.** -/
theorem isCompositeSeamPairing_firstMap {f₁ : List (c₀.gaugeData.variables Unit).Point → StateRing}
    (hf : f₁ ∈ formalFunctionals _ StateRing) :
    IsCompositeSeamPairing (c₁ := c₀) (c₂ := emptyBases) (ι := Unit) (gluingEmpty P) f₁ one
      (comap (firstMap c₀) f₁) := by
  rw [← mul_one' (comap (firstMap c₀) f₁), ← IntervalWitness.comap_one (behindMap c₀)]
  refine isCompositeSeamPairing_mul _ hf one_mem _ _ (r₁ := onFirst c₀) (r₂ := onNothingBehind c₀)
    ?_ ?_ ?_
  · rintro ⟨⟨b, i, r | r⟩ | a, v⟩ <;> first | exact isEmptyElim r | rfl
  · rintro ⟨⟨b, i, r | r⟩ | a, v⟩ <;> first | exact isEmptyElim r | rfl
  rintro ⟨⟨b, i, r | r⟩ | ⟨b, I, q⟩, α⟩
  · exact ⟨rfl, rfl⟩
  · exact isEmptyElim r
  refine ⟨α, 0, rfl, rfl, fun s => (s : Empty).elim, ?_⟩
  rcases q with _ | q
  · funext y
    exact ContinuousAlternatingMap.ext fun v => congrArg _ (Subsingleton.elim _ _)
  · funext y
    exact ContinuousAlternatingMap.ext fun v =>
      ((α.1 y).map_coord_zero (0 : Fin (q + 1))
        (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)).trans
      ((Manifold.pullback (𝓡 0) (𝓡 0) (gluingEmpty P).outer _ y).map_coord_zero (0 : Fin (q + 1))
        (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)).symm

open IntervalWitness in
instance : Unique ((IntervalWitness.bases 1).gaugeData.Res ⊕ emptyBases.gaugeData.Res) :=
  ⟨⟨Sum.inl (point 1)⟩, fun r => match r with
    | .inr e => (show IsEmpty (ResidualSpace.ofBases emptyBases).Res from inferInstance).elim e
    | .inl e => congrArg Sum.inl (Subsingleton.elim (α := (space 1).Res) e (point 1))⟩

end FieldTheoryResults.BVBFV.UnionModel

end
