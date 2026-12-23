/-
Monodromies at two markings of one closed framed manifold correspond.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.EdgeTransport
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.MappingLoops
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.MarkingChange

/-!
# Monodromy and change of marking

For two markings of one closed framed manifold the values of a field theory at the two closed
cells are isomorphic by an isomorphism that carries the monodromy of each mapping loop of a class
at the one to that of each mapping loop of the class at the other.

## Main results

* `BraidedDualizability.FFT.exists_markingEdges`: the edges and squares at two markings.
* `BraidedDualizability.FFT.exists_iso_monodromy`: the isomorphism.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open scoped Manifold ContDiff

namespace BraidedDualizability.FFT

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {hFr : Manifold.IsTangentFraming Fr}

omit [NeZero n] in
/-- A face of the map that classifies a simplex of the framed bordisms classifies that face of
the simplex. -/
theorem comp_yonedaEquiv_symm_up {K : Fin (1 + n) → SimplexCategory} {l : ℕ} (j : Fin (l + 2))
    (τ : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op K)) _⦋l + 1⦌) :
    SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm τ =
      SSet.yonedaEquiv.symm ((((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op K)).δ j τ) :=
  SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)

/-- For two markings of one closed framed manifold there are edges of cells from the one cell to
the other and back, triangles on both round trips with a degenerate side, and for every class a
square on the edge between two mapping loops of it. -/
theorem exists_markingEdges
    (p p' : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n (zeroIndex 1)))) _⦋0⦌)
    (hp : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) p.down M Fr)
    (hp' : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) p'.down M Fr)
    {r r' : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {j' : M → (Fin r' → ℝ) × (Fin n → ℝ)}
    (hj : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) p.down M Fr j)
    (hj' : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) p'.down M Fr j') :
    ∃ (γ γ' : Δ[1] ⟶ ((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex)))
      (τ τ' : Δ[2] ⟶ ((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex))),
      (intervalVertex 0 ≫ γ = SSet.const (objCell n p) ∧
        intervalVertex 1 ≫ γ = SSet.const (objCell n p')) ∧
      (intervalVertex 0 ≫ γ' = SSet.const (objCell n p') ∧
        intervalVertex 1 ≫ γ' = SSet.const (objCell n p)) ∧
      (SSet.stdSimplex.δ 2 ≫ τ = γ ∧ SSet.stdSimplex.δ 0 ≫ τ = γ' ∧
        SSet.stdSimplex.δ 1 ≫ τ = SSet.const (objCell n p)) ∧
      (SSet.stdSimplex.δ 2 ≫ τ' = γ' ∧ SSet.stdSimplex.δ 0 ≫ τ' = γ ∧
        SSet.stdSimplex.δ 1 ≫ τ' = SSet.const (objCell n p')) ∧
      ∀ a : Manifold.FramedMCG hFr,
        ∃ (c c' : Δ[1] ⟶ ((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex)))
          (σ σ' : Δ[2] ⟶ ((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex))),
          (∀ i, intervalVertex i ≫ c = SSet.const (objCell n p)) ∧
          (∀ i, intervalVertex i ≫ c' = SSet.const (objCell n p')) ∧
          PBordFrGamma.IsMappingLoop (K := bordLevel n objIndex) (SSet.yonedaEquiv c).down M hFr
            j a ∧
          PBordFrGamma.IsMappingLoop (K := bordLevel n objIndex) (SSet.yonedaEquiv c').down M hFr
            j' a ∧
          SSet.stdSimplex.δ 2 ≫ σ = c ∧ SSet.stdSimplex.δ 0 ≫ σ = γ ∧
          SSet.stdSimplex.δ 2 ≫ σ' = γ ∧ SSet.stdSimplex.δ 0 ≫ σ' = c' ∧
          SSet.stdSimplex.δ 1 ≫ σ = SSet.stdSimplex.δ 1 ≫ σ' := by
  obtain ⟨hp₀, hj₀⟩ := isMarking_toZero p hp hj objIndex_eq
  obtain ⟨hp₀', hj₀'⟩ := isMarking_toZero p' hp' hj' objIndex_eq
  obtain ⟨γ, γ', ⟨g₀, g₁⟩, ⟨g₀', g₁'⟩, ⟨τ, t₂, t₀, t₁⟩, ⟨τ', t₂', t₀', t₁'⟩, hsq⟩ :=
    exists_markingChange hp₀ hj₀ hp₀' hj₀' (hF := hFr)
  let L₀ := ((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex))
  let up : ∀ {l : ℕ}, (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (bordLevel n objIndex))) _⦋l⦌ →
      (Δ[l] ⟶ L₀) := fun x => SSet.yonedaEquiv.symm (ULift.up x)
  have hend : ∀ (i : Fin 2) (e : (((PBordFrGamma n n).obj (1 : ℕ)).obj
      (op (bordLevel n objIndex))) _⦋1⦌) (z : L₀ _⦋0⦌),
      StableStrTuple.spatial (fun _ : Fin 1 => i) e = z.down →
        intervalVertex i ≫ up e = SSet.const z := fun i e z h => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (congrArg ULift.up h)
    fin_cases i <;> rfl
  have hface : ∀ {l : ℕ} (i : Fin (l + 2)) (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj
      (op (bordLevel n objIndex))) _⦋l + 1⦌),
      SSet.stdSimplex.δ i ≫ up x = up (StableStrTuple.spatial (Fin.succAbove i) x) :=
    fun i x => comp_yonedaEquiv_symm_up i (ULift.up x)
  have hconst : ∀ z : L₀ _⦋0⦌, up (StableStrTuple.spatial (fun _ : Fin 2 => (0 : Fin 1)) z.down) =
      SSet.const z := fun z => by
    exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)
  refine ⟨up γ, up γ', up τ, up τ', ⟨hend 0 γ _ g₀, hend 1 γ _ g₁⟩,
    ⟨hend 0 γ' _ g₀', hend 1 γ' _ g₁'⟩,
    ⟨(hface _ _).trans (congrArg up t₂), (hface _ _).trans (congrArg up t₀),
      ((hface _ _).trans (congrArg up t₁)).trans (hconst (objCell n p))⟩,
    ⟨(hface _ _).trans (congrArg up t₂'), (hface _ _).trans (congrArg up t₀'),
      ((hface _ _).trans (congrArg up t₁')).trans (hconst (objCell n p'))⟩, fun a => ?_⟩
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨σ, σ', s₂, s₀, s₂', s₀', s₁⟩ := hsq φ
  refine ⟨up (canonicalLoop hp₀ hj₀ φ), up (canonicalLoop hp₀' hj₀' φ), up σ, up σ',
    fun i => hend i _ _ (spatial_canonicalLoop hp₀ hj₀ i),
    fun i => hend i _ _ (spatial_canonicalLoop hp₀' hj₀' i), ?_, ?_,
    (hface _ _).trans (congrArg up s₂), (hface _ _).trans (congrArg up s₀),
    (hface _ _).trans (congrArg up s₂'), (hface _ _).trans (congrArg up s₀'),
    ((hface _ _).trans (congrArg up s₁)).trans (hface _ _).symm⟩
  · exact Eq.mpr (congrArg (fun x => PBordFrGamma.IsMappingLoop (K := bordLevel n objIndex)
      (ULift.down x) M hFr j (QuotientGroup.mk φ)) (Equiv.apply_symm_apply SSet.yonedaEquiv _))
      (isMappingLoop_canonicalLoop hp₀ hj₀)
  · exact Eq.mpr (congrArg (fun x => PBordFrGamma.IsMappingLoop (K := bordLevel n objIndex)
      (ULift.down x) M hFr j' (QuotientGroup.mk φ)) (Equiv.apply_symm_apply SSet.yonedaEquiv _))
      (isMappingLoop_canonicalLoop hp₀' hj₀')

/-- Let two loops of one label have one monodromy at each of two closed cells, and let edges
between the cells be given with triangles on both round trips and for every label a square on
the edge between two loops of it. Then the values of a theory at the two cells are isomorphic by
an isomorphism that carries the monodromy of a loop of a label at the one to that of each loop of
the label at the other. -/
theorem exists_iso_monodromy (k : ℕ) {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)}
    (Z : (symmMonoidalFun F A).Obj) {e : (F.obj (0 : ℕ)).Obj}
    (P : Contraction (F.obj (0 : ℕ)) e)
    (hmono : ∀ L, IsComponentwiseMono (((emptyBoundaryIncl k F).app (1 : ℕ)).app L))
    (p p' : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌)
    (hu : closedCells.HasUnitFaces k F (zeroIndex 1) p)
    (hu' : closedCells.HasUnitFaces k F (zeroIndex 1) p') {G : Type*}
    (loop loop' : G → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex k ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop)
    (huniq : ∀ a q hq r hr,
      loop a (q ≫ closedCells.toCell k F ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) →
      loop a (r ≫ closedCells.toCell k F ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) →
        monodromy k Z (x := closedCells.ofCell (n := 1) k F (zeroIndex 1) p hu) q hq =
          monodromy k Z r hr)
    (huniq' : ∀ a q hq r hr,
      loop' a (q ≫ closedCells.toCell k F ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) →
      loop' a (r ≫ closedCells.toCell k F ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) →
        monodromy k Z (x := closedCells.ofCell (n := 1) k F (zeroIndex 1) p' hu') q hq =
          monodromy k Z r hr)
    (hdata : ∃ (γ γ' : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k objIndex)))
      (τ τ' : Δ[2] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k objIndex))),
      (intervalVertex 0 ≫ γ = SSet.const (objCell k p) ∧
        intervalVertex 1 ≫ γ = SSet.const (objCell k p')) ∧
      (intervalVertex 0 ≫ γ' = SSet.const (objCell k p') ∧
        intervalVertex 1 ≫ γ' = SSet.const (objCell k p)) ∧
      (SSet.stdSimplex.δ 2 ≫ τ = γ ∧ SSet.stdSimplex.δ 0 ≫ τ = γ' ∧
        SSet.stdSimplex.δ 1 ≫ τ = SSet.const (objCell k p)) ∧
      (SSet.stdSimplex.δ 2 ≫ τ' = γ' ∧ SSet.stdSimplex.δ 0 ≫ τ' = γ ∧
        SSet.stdSimplex.δ 1 ≫ τ' = SSet.const (objCell k p')) ∧
      ∀ a, ∃ (c c' : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k objIndex)))
          (σ σ' : Δ[2] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k objIndex))),
          (∀ i, intervalVertex i ≫ c = SSet.const (objCell k p)) ∧
          (∀ i, intervalVertex i ≫ c' = SSet.const (objCell k p')) ∧ loop a c ∧ loop' a c' ∧
          SSet.stdSimplex.δ 2 ≫ σ = c ∧ SSet.stdSimplex.δ 0 ≫ σ = γ ∧
          SSet.stdSimplex.δ 2 ≫ σ' = γ ∧ SSet.stdSimplex.δ 0 ≫ σ' = c' ∧
          SSet.stdSimplex.δ 1 ≫ σ = SSet.stdSimplex.δ 1 ≫ σ') :
    ∃ θ : (hoCat.map (symmMonoidalFun.closedCellsValue (n := 1) k Z)).obj
          (hoCat.mk (closedCells.ofCell (n := 1) k F (zeroIndex 1) p hu)) ≅
        (hoCat.map (symmMonoidalFun.closedCellsValue (n := 1) k Z)).obj
          (hoCat.mk (closedCells.ofCell (n := 1) k F (zeroIndex 1) p' hu')),
      ∀ a q hq q' hq',
        loop a (q ≫ closedCells.toCell k F ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) →
        loop' a (q' ≫ closedCells.toCell k F ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) →
          monodromy k Z q hq ≫ θ.hom = θ.hom ≫ monodromy k Z q' hq' := by
  obtain ⟨γ, γ', τ, τ', ⟨g₀, g₁⟩, ⟨g₀', g₁'⟩, ⟨t₂, t₀, t₁⟩, ⟨t₂', t₀', t₁'⟩, hsq⟩ := hdata
  let α := symmMonoidalFun.strictify Z
  let kB := fun m L => symmMonoidalFun.kanComplex_resolution_obj_obj A m L
  obtain ⟨θ, hθ⟩ := exists_iso_map_homOfPath_comp k α kB P hmono hu hu' g₀ g₁ g₀' g₁'
    t₂ t₀ t₁ t₂' t₀' t₁'
  refine ⟨θ, fun a q hq q' hq' hl hl' => ?_⟩
  obtain ⟨c, c', σ, σ', hc, hc', lc, lc', s₂, s₀, s₂', s₀', s₁⟩ := hsq a
  obtain ⟨d, hd, cd⟩ := exists_path_of_edge k hmono (fun _ => p) (fun _ => hu) c hc
  obtain ⟨d', hd', cd'⟩ := exists_path_of_edge k hmono (fun _ => p') (fun _ => hu') c' hc'
  have key := hθ d hd d' hd' ⟨σ, σ', s₂.trans cd.symm, s₀, s₂', s₀'.trans cd'.symm, s₁⟩
  refine (congrArg (· ≫ θ.hom) (huniq a q hq d hd hl (Eq.mpr (congrArg (loop a) cd) lc))).trans ?_
  exact key.trans (congrArg (θ.hom ≫ ·)
    (huniq' a q' hq' d' hd' hl' (Eq.mpr (congrArg (loop' a) cd') lc')).symm)

end BraidedDualizability.FFT
