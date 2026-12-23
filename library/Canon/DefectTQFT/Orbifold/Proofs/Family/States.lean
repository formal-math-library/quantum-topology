import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.DefectTQFT.Orbifold.Proofs.Family.Extension
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The states of the triangulation family

Every closed oriented manifold has an ordered triangulation: in dimension zero a vertex has the
sign of its point, in positive dimension the signs are those of a fundamental cycle. Every bordism
has a triangulation with given ends whose ends are full.

## Main definitions

* `DefectTQFT.BordismTriangulation.IsFull`: the two ends are full and share no edge.
* `DefectTQFT.FullEndsTriangulation.toBordismTriangulation`: with its signs.

## Main results

* `DefectTQFT.exists_signs_euclideanSpace_zero`: the signs of a manifold of dimension zero.
* `DefectTQFT.nonempty_orderedTriangulation`, `DefectTQFT.exists_bordismTriangulation`
-/

open Module Function AbstractSimplicialComplex AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT

/-- The vertices of a triangulated oriented manifold of dimension zero have signs that make a
fundamental cycle. -/
theorem exists_signs_euclideanSpace_zero {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [IsManifold (𝓡 0) 1 M]
    (o : Manifold.Orientation (𝓡 0) M) (T : TriangulationB M) :
    ∃ ε : T.Simplex 0 → ℤˣ, Manifold.IsFundamentalCycle o (T.signedChain ε) := by
  classical
  have : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :=
    ⟨fun i => (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)) i).elim0⟩
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)) :=
    (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)
  let p : stdSimplex ℝ (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  let ε : T.Simplex 0 → ℤˣ := fun s =>
    if e.orientation = o.toFun (s.toSingular p) then 1 else -1
  refine ⟨ε, finrank_euclideanSpace_fin, by simp [singularChainBoundary], fun x hx => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : T.Simplex 0, s.toSingular p = x := by
    have h : ∃ (s : T.Simplex (finrank ℝ (EuclideanSpace ℝ (Fin 0))))
        (b : stdSimplex ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 1))),
        (∀ i, 0 < b i) ∧ s.toSingular b ∈ ({x} : Set M) :=
      T.exists_simplex_toSingular_mem hx ((isOpen_discrete _).mem_nhds rfl)
    rw [finrank_euclideanSpace_fin] at h
    obtain ⟨s, b, -, hb⟩ := h
    exact ⟨s, (congrArg s.toSingular (Subsingleton.elim p b)).trans hb⟩
  refine ⟨fun _ => 0, e, p, s.toSSet, 0,
    ∑ t ∈ Finset.univ.erase s, Finsupp.single t.toSSet ((ε t : ℤˣ) : ℤ), (ε s : ℤ),
    fun i => isEmptyElim i, ?_, fun _ => zero_lt_one, Subsingleton.elim _ _, fun t => ⟨?_, ?_⟩,
    ?_, ?_⟩
  · subst hs
    rcases (e.orientation.eq_or_eq_neg (o.toFun (s.toSingular p)) (by simp)) with he | he
    · exact Or.inl ⟨he, congrArg Units.val (if_pos he)⟩
    · exact Or.inr ⟨he, congrArg Units.val
        (if_neg fun h => Module.Ray.ne_neg_self _ (h.symm.trans he))⟩
  · rw [Subsingleton.elim (∑ k, _) (extChartAt (𝓡 0) x x)]
    exact mem_extChartAt_target x
  · rw [Subsingleton.elim (∑ k, _) (extChartAt (𝓡 0) x x), extChartAt_to_inv]
    exact (congrArg s.toSingular (Subsingleton.elim t p)).trans hs
  · refine Submodule.sum_mem _ fun t ht => ?_
    refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
    refine (Finset.mem_erase.1 ht).1 ?_
    rw [TriangulationB.Simplex.toMap_toSSet, ← hs] at hy
    exact TriangulationB.Simplex.eq_of_toSingular_eq (fun _ => one_ne_zero) hy
  · rw [map_zero, TriangulationB.signedChain, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    abel

variable {m : ℕ}

/-- A triangulation of class `C¹` of a closed oriented manifold has fundamental signs. -/
theorem exists_sign {X : BordismB.ClosedOrientedManifold m} (T : TriangulationB X.carrier)
    (hT : T.IsOfClass (𝓡 m) 1) : ∃ ε : T.Simplex m → ℤˣ,
      Manifold.IsFundamentalCycle X.orientation (T.signedChain ε) := by
  cases m with
  | zero => exact exists_signs_euclideanSpace_zero X.orientation T
  | succ d =>
    exact hT.exists_signedChain_isFundamentalCycle X.orientation finrank_euclideanSpace_fin

/-- Every closed oriented manifold has an ordered triangulation. -/
theorem nonempty_orderedTriangulation (X : BordismB.ClosedOrientedManifold m) :
    Nonempty (OrderedTriangulation X) := by
  obtain ⟨T, hT⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡 m) (M := X.carrier)
  obtain ⟨ε, hε⟩ := exists_sign T hT
  exact ⟨⟨T, hT, ε, hε⟩⟩

variable {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- The ends of a triangulated bordism are full: a set of vertices of one end is a simplex only
if it is one of that end, and no edge joins the two. -/
structure BordismTriangulation.IsFull (t : BordismTriangulation W τ₁ τ₂) : Prop where
  inVertex_reflect : ∀ s, s.image t.inVertex ∈ t.toTriangulation.faces →
    s ∈ τ₁.toTriangulation.faces
  outVertex_reflect : ∀ s, s.image t.outVertex ∈ t.toTriangulation.faces →
    s ∈ τ₂.toTriangulation.faces
  ne : ∀ a b, t.inVertex a ≠ t.outVertex b
  notMem : ∀ a b, {t.inVertex a, t.outVertex b} ∉ t.toTriangulation.faces

/-- The point of the half-line with coordinate zero. -/
theorem halfLineMk_zero_eq {t : EuclideanHalfSpace 1} (ht : t.1 0 = 0) :
    Manifold.halfLineMk 0 = t :=
  Subtype.ext (PiLp.ext fun i => by
    rw [Fin.fin_one_eq_zero i, ht]
    exact (BordismB.halfLine_coord_eq_zero_iff _).2 rfl)

namespace FullEndsTriangulation

variable {T₀ : TriangulationB X.carrier} {T₁ : TriangulationB Y.carrier}

/-- A triangulation with full ends has fundamental signs. -/
theorem exists_sign (A : FullEndsTriangulation W T₀ T₁) :
    ∃ ε : A.T.Simplex (m + 1) → ℤˣ,
      Manifold.IsFundamentalCycle W.orientation (A.T.signedChain ε) :=
  A.isOfClass.exists_signedChain_isFundamentalCycle W.orientation finrank_euclideanSpace_fin

/-- The fundamental signs of a triangulation with full ends. -/
def sign (A : FullEndsTriangulation W T₀ T₁) : A.T.Simplex (m + 1) → ℤˣ :=
  A.exists_sign.choose

/-- The signs are fundamental. -/
theorem isFundamentalCycle_sign (A : FullEndsTriangulation W T₀ T₁) :
    Manifold.IsFundamentalCycle W.orientation (A.T.signedChain A.sign) :=
  A.exists_sign.choose_spec

/-- A triangulation with full ends, with its signs, as a triangulated bordism between ordered
triangulations of the ends. -/
def toBordismTriangulation
    (A : FullEndsTriangulation W τ₁.toTriangulation τ₂.toTriangulation) :
    BordismTriangulation W τ₁ τ₂ where
  toTriangulation := A.T
  isOfClass := A.isOfClass
  sign := A.sign
  isFundamentalCycle := A.isFundamentalCycle_sign
  inVertex := A.ι₀
  outVertex := A.ι₁
  strictMono_inVertex := A.strictMono₀
  strictMono_outVertex := A.strictMono₁
  inVertex_mem s hs := (A.mem_iff₀ s).2 hs
  outVertex_mem s hs := (A.mem_iff₁ s).2 hs
  inVertex_apply y y' _ ht h := halfLineMk_zero_eq ht ▸ A.apply₀ y y' h
  outVertex_apply y y' _ ht h := halfLineMk_zero_eq ht ▸ A.apply₁ y y' h

/-- Its ends are full. -/
theorem isFull_toBordismTriangulation
    (A : FullEndsTriangulation W τ₁.toTriangulation τ₂.toTriangulation) :
    A.toBordismTriangulation.IsFull :=
  ⟨fun s => (A.mem_iff₀ s).1, fun s => (A.mem_iff₁ s).1, A.ne, A.notMem⟩

end FullEndsTriangulation

/-- A triangulated bordism with full ends, without its signs. -/
def BordismTriangulation.IsFull.toFullEnds {t : BordismTriangulation W τ₁ τ₂} (h : t.IsFull) :
    FullEndsTriangulation W τ₁.toTriangulation τ₂.toTriangulation where
  T := t.toTriangulation
  isOfClass := t.isOfClass
  ι₀ := t.inVertex
  ι₁ := t.outVertex
  strictMono₀ := t.strictMono_inVertex
  strictMono₁ := t.strictMono_outVertex
  mem_iff₀ s := ⟨h.inVertex_reflect s, t.inVertex_mem s⟩
  mem_iff₁ s := ⟨h.outVertex_reflect s, t.outVertex_mem s⟩
  ne := h.ne
  notMem := h.notMem
  apply₀ y y' hy := t.inVertex_apply y y' _ ((BordismB.halfLine_coord_eq_zero_iff _).2 rfl) hy
  apply₁ y y' hy := t.outVertex_apply y y' _ ((BordismB.halfLine_coord_eq_zero_iff _).2 rfl) hy

/-- The signs of a triangulated bordism are the only fundamental ones. -/
theorem BordismTriangulation.sign_eq (t : BordismTriangulation W τ₁ τ₂)
    {ε : t.toTriangulation.Simplex (m + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle W.orientation (t.toTriangulation.signedChain ε)) :
    t.sign = ε :=
  t.isOfClass.signs_unique hε t.isFundamentalCycle

/-- Ordered triangulations of the ends extend to a triangulation of the bordism with full ends. -/
theorem exists_bordismTriangulation (W : BordismB X Y) (τ₁ : OrderedTriangulation X)
    (τ₂ : OrderedTriangulation Y) : ∃ t : BordismTriangulation W τ₁ τ₂, t.IsFull := by
  obtain ⟨A⟩ := exists_triangulation_fullEnds W τ₁.isOfClass τ₂.isOfClass
  exact ⟨A.toBordismTriangulation, A.isFull_toBordismTriangulation⟩

end DefectTQFT

end
