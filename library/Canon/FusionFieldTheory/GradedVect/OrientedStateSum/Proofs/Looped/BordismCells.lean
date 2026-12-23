/-
Cells of bordisms out of and into the empty surface.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.HalfCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamCells
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.FusionFieldTheory.Closed.Congr
import Canon.Lemmas.HigherCat.HoArrow

/-!
# Cells of bordisms

A closed oriented surface is, with one framed embedding, an object of the closed cells of
dimension two. A bordism out of the empty surface into it has a cell from a unit object to this
object, the lower edge of the seam of its double, and one into the empty surface a cell to a unit
object. If two bordisms compose to a closed manifold, their cells compose to a cell that is this
manifold.

## Main definitions and results

* `FusionFieldTheory.IsLowerCell`, `FusionFieldTheory.IsUpperCell`: the cells of bordisms.
* `FusionFieldTheory.exists_seamSurfaceVertex`: the vertex of a framed surface.
* `FusionFieldTheory.exists_isLowerCell`, `FusionFieldTheory.exists_isUpperCell`: existence.
* `FusionFieldTheory.IsLowerCell.exists_comp_eq`: **the cut**.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat BordismB
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {φ : Q → OrthonormalFrameB 3 E}
  {L : ClosedOrientedManifold 2} {r : ℕ} {e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
  {g : L.carrier → X} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
  {x : (closedCells 2 (n := 1) (oriented E)).Obj}

/-- The morphism `a` is the lower edge of the seam simplex of the double of a bordism that
represents `f`. -/
def IsLowerCell (φ : Q → OrthonormalFrameB 3 E) (e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ))
    (g : L.carrier → X) (A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y))
    (f : ClosedOrientedManifold.empty 2 ⟶ L)
    (a : hoCat.mk (unitObject (oriented E) (seamUnit E 0)) ⟶ hoCat.mk x) : Prop :=
  ∃ (W : BordismB (ClosedOrientedManifold.empty 2) L)
    (D : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    (a₁ : W.carrier → D.carrier) (a₂ : W.reverse.carrier → D.carrier) (R : ℕ)
    (j : D.carrier → (Fin R → ℝ) × (Fin 3 → ℝ))
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0)
    (t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E) ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
      (seamFace (SimplexCategory.δ (2 : Fin 3)) t))
    (hs : edgeSource (closedCells 2 (n := 1) (oriented E)).zeroSlice
        (loopedCell (oriented E) ⦋1⦌ (seamFace (SimplexCategory.δ (2 : Fin 3)) t) h) =
      (closedCells 2 (n := 1) (oriented E)).objZero (unitObject (oriented E) (seamUnit E 0)))
    (ht : edgeTarget (closedCells 2 (n := 1) (oriented E)).zeroSlice
        (loopedCell (oriented E) ⦋1⦌ (seamFace (SimplexCategory.δ (2 : Fin 3)) t) h) =
      (closedCells 2 (n := 1) (oriented E)).objZero x),
    BordismB.Hom.mk W = f ∧ IsGluing W W.reverse D a₁ a₂ ∧
      range a₁ = {y | (j y).2 2 ≤ 0} ∧
      IsSeamSimplex φ D.orientation e g A (bicollar W W.reverse a₁ a₂) j σ ∧
      (t.1.1 = seamIntervals ∧ t.1.2 0 = σ.graphInf) ∧ a = loopedHom _ h hs ht

/-- The morphism `b` is the upper edge of the seam simplex of the double of a bordism that
represents `f`. -/
def IsUpperCell (φ : Q → OrthonormalFrameB 3 E) (e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ))
    (g : L.carrier → X) (A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y))
    (f : L ⟶ ClosedOrientedManifold.empty 2)
    (b : hoCat.mk x ⟶ hoCat.mk (unitObject (oriented E) (seamUnit E 2))) : Prop :=
  ∃ (W : BordismB L (ClosedOrientedManifold.empty 2))
    (D : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    (a₁ : W.reverse.carrier → D.carrier) (a₂ : W.carrier → D.carrier) (R : ℕ)
    (j : D.carrier → (Fin R → ℝ) × (Fin 3 → ℝ))
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0)
    (t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E) ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
      (seamFace (SimplexCategory.δ (0 : Fin 3)) t))
    (hs : edgeSource (closedCells 2 (n := 1) (oriented E)).zeroSlice
        (loopedCell (oriented E) ⦋1⦌ (seamFace (SimplexCategory.δ (0 : Fin 3)) t) h) =
      (closedCells 2 (n := 1) (oriented E)).objZero x)
    (ht : edgeTarget (closedCells 2 (n := 1) (oriented E)).zeroSlice
        (loopedCell (oriented E) ⦋1⦌ (seamFace (SimplexCategory.δ (0 : Fin 3)) t) h) =
      (closedCells 2 (n := 1) (oriented E)).objZero (unitObject (oriented E) (seamUnit E 2))),
    BordismB.Hom.mk W = f ∧ IsGluing W.reverse W D a₁ a₂ ∧
      range a₂ = {y | 0 ≤ (j y).2 2} ∧
      IsSeamSimplex φ D.orientation e g A (bicollar W.reverse W a₁ a₂) j σ ∧
      (t.1.1 = seamIntervals ∧ t.1.2 0 = σ.graphInf) ∧ b = loopedHom _ h hs ht

/-- An edge of a seam with its two ends. -/
theorem exists_seamEdge {t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌}
    (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E) ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))
      t)
    {v : Fin 3 → (closedCells 2 (n := 1) (oriented E)).Obj}
    (hv : ∀ i, triangleVertex (closedCells 2 (n := 1) (oriented E)).zeroSlice
        (loopedCell (oriented E) ⦋2⦌ t h) i =
      (closedCells 2 (n := 1) (oriented E)).objZero (v i)) (i : Fin 3) :
    edgeSource (closedCells 2 (n := 1) (oriented E)).zeroSlice
        (loopedCell (oriented E) ⦋1⦌ (seamFace (SimplexCategory.δ i) t) (h.map_loopIndexMap _)) =
      (closedCells 2 (n := 1) (oriented E)).objZero (v (i.succAbove 0)) ∧
    edgeTarget (closedCells 2 (n := 1) (oriented E)).zeroSlice
        (loopedCell (oriented E) ⦋1⦌ (seamFace (SimplexCategory.δ i) t) (h.map_loopIndexMap _)) =
      (closedCells 2 (n := 1) (oriented E)).objZero (v (i.succAbove 1)) := by
  have hq := loopedCell_map (oriented E) (SimplexCategory.δ i) t h
  exact ⟨(congrArg _ hq.symm).trans ((edgeSource_δ _ _ i).trans (hv _)),
    (congrArg _ hq.symm).trans ((edgeTarget_δ _ _ i).trans (hv _))⟩

/-- A structured manifold cut at the seam with the middle of a surface vertex, with its edges. -/
theorem exists_seamVertex_edges {M : Type} {R : ℕ} {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0}
    (hI : σ.I = seamIntervals) (hM : σ.M = range (ambientPoint j))
    (hc : ∀ y, (j y).2 0 = 0 ∧ (j y).2 1 = 0 ∧ |(j y).2 2| < 4)
    {p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p)
    (hpI : p.1.1 = seamSurfaceIntervals)
    (hmid : σ.graphInf ∩ {z | |z.1.1.2.1 2| < 1 / 2} = p.1.2 0) :
    ∃ (t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌)
      (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
        ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)) t),
      t.1.1 = seamIntervals ∧ t.1.2 0 = σ.graphInf ∧
      ∀ i, triangleVertex (closedCells 2 (n := 1) (oriented E)).zeroSlice
          (loopedCell (oriented E) ⦋2⦌ t h) i =
        (closedCells 2 (n := 1) (oriented E)).objZero (![unitObject (oriented E) (seamUnit E 0),
          surfaceObj p hp, unitObject (oriented E) (seamUnit E 2)] i) := by
  have hpt : ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E σ.graphInf,
      y.2.1 0 = 0 ∧ y.2.1 1 = 0 ∧ |y.2.1 2| < 4 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨m, -, hm⟩ := exists_of_mem_graphInf (s := univ) (hM.trans image_univ.symm) hz
    change z.1.1.2.1 0 = 0 ∧ z.1.1.2.1 1 = 0 ∧ |z.1.1.2.1 2| < 4
    rw [hm]
    exact hc m
  obtain ⟨t, h, d₀, d₂, htI, htG, -, h₁, -⟩ := exists_seamVertex σ hI hpt p hp hpI hmid
  refine ⟨t, h, htI, htG, fun i => ?_⟩
  have hlt : ∀ z ∈ t.1.2 0, |z.1.1.2.1 2| < 4 := fun z hz =>
    (hpt _ ⟨z, htG.le hz, rfl⟩).2.2
  fin_cases i
  · exact triangleVertex_seam_end htI hlt h (by decide)
  · exact h₁
  · exact triangleVertex_seam_end htI hlt h (by decide)

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] {pr : Q → X}

omit [TopologicalSpace Q] in
/-- **The vertex of a framed surface.** -/
theorem exists_seamSurfaceVertex (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (hei : Function.Injective e)
    (hde : ∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y))
    (he0 : ∀ y, (e y).2 = 0) (hA : IsFraming φ L.orientation e g A) :
    ∃ p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌,
      p.1.1 = seamSurfaceIntervals ∧
      p.1.2 0 = productGraph (l := 0) (fun _ => e) seamSurfaceIntervals (fun q => g q.2.1)
        (fun q => A q.2.1) ∧ IsSurface φ p L.orientation e := by
  obtain ⟨p, hI, hG, -, hp⟩ := exists_isSurface_of_isFraming he hei hde seamSurfaceIntervals
    (fun y => by
      have h0 : (e y).2 0 = 0 := congrFun (he0 y) 0
      have h1 : (e y).2 1 = 0 := congrFun (he0 y) 1
      rw [h0, h1]
      exact ⟨⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩,
        show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩)
    (g := fun q => g q.1) (fun q => A q.1) (hA.1.comp continuous_fst)
    (hA.2.1.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) fun _ => hA
  exact ⟨p, hI, hG, hp⟩

variable (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
  (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hei : Function.Injective e)
  (hde : ∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y))
  (he0 : ∀ y, (e y).2 = 0) (hA : IsFraming φ L.orientation e g A)
  {p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  (hp : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p)
  (hpI : p.1.1 = seamSurfaceIntervals)
  (hpG : p.1.2 0 = productGraph (l := 0) (fun _ => e) seamSurfaceIntervals (fun q => g q.2.1)
    fun q => A q.2.1)

include hφ he hei hde he0 hA hpI hpG in
/-- Every class of bordisms out of the empty surface has a cell. -/
theorem exists_isLowerCell (f : ClosedOrientedManifold.empty 2 ⟶ L) :
    ∃ a, IsLowerCell (x := surfaceObj p hp) φ e g A f a := by
  obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
  obtain ⟨D, a₁, a₂, R, j, σ, hD, hr, hσ⟩ := exists_seamSimplex_left hφ he hei hde he0 hA W
  obtain ⟨t, h, htI, htG, hv⟩ := exists_seamVertex_edges hσ.2.2.1.1 hσ.2.2.1.2 hσ.2.1 hp hpI
    (hσ.2.2.2.2.2.trans hpG.symm)
  obtain ⟨hs, ht⟩ := exists_seamEdge h hv 2
  exact ⟨_, W, D, a₁, a₂, R, j, σ, t, h.map_loopIndexMap _, hs, ht, rfl, hD, hr, hσ,
    ⟨htI, htG⟩, rfl⟩

include hφ he hei hde he0 hA hpI hpG in
/-- Every class of bordisms into the empty surface has a cell. -/
theorem exists_isUpperCell (f : L ⟶ ClosedOrientedManifold.empty 2) :
    ∃ b, IsUpperCell (x := surfaceObj p hp) φ e g A f b := by
  obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
  obtain ⟨D, a₁, a₂, R, j, σ, hD, hr, hσ⟩ := exists_seamSimplex_right hφ he hei hde he0 hA W
  obtain ⟨t, h, htI, htG, hv⟩ := exists_seamVertex_edges hσ.2.2.1.1 hσ.2.2.1.2 hσ.2.1 hp hpI
    (hσ.2.2.2.2.2.trans hpG.symm)
  obtain ⟨hs, ht⟩ := exists_seamEdge h hv 0
  exact ⟨_, W, D, a₁, a₂, R, j, σ, t, h.map_loopIndexMap _, hs, ht, rfl, hD, hr, hσ,
    ⟨htI, htG⟩, rfl⟩

include hφ hei hpI hpG in
/-- **The cut.** If two classes compose to a closed manifold, their cells compose to the class of
a cell that is this manifold. -/
theorem IsLowerCell.exists_comp_eq {f : ClosedOrientedManifold.empty 2 ⟶ L}
    {f' : L ⟶ ClosedOrientedManifold.empty 2} {a} {b}
    (ha : IsLowerCell (x := surfaceObj p hp) φ e g A f a)
    (hb : IsUpperCell (x := surfaceObj p hp) φ e g A f' b) {M : ClosedOrientedManifold 3}
    [SecondCountableTopology M.carrier]
    (hM : f ≫ f' = BordismB.Hom.mk M.toBordism) :
    ∃ (q : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋0⦌)
      (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
      (hs : edgeSource (closedCells 2 (n := 1) (oriented E)).zeroSlice
          (loopedCell (oriented E) ⦋1⦌ q h) =
        (closedCells 2 (n := 1) (oriented E)).objZero (unitObject (oriented E) (seamUnit E 0)))
      (ht : edgeTarget (closedCells 2 (n := 1) (oriented E)).zeroSlice
          (loopedCell (oriented E) ⦋1⦌ q h) =
        (closedCells 2 (n := 1) (oriented E)).objZero (unitObject (oriented E) (seamUnit E 2)))
      (p₁ : (((oriented E).obj (1 : ℕ)).obj (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌),
      p₁ ≍ q ∧ PBordStrGamma.IsClosedOrientedManifold pr φ p₁
        (Manifold.OverHalfSpace 3 M.carrier)
        (Manifold.OverHalfSpace.orientation 3 M.orientation) ∧
      a ≫ b = loopedHom q h hs ht := by
  obtain ⟨W₁, D₁, b₁, b₂, R₁, j₁, σ₁, t₁, h₁, hs₁, ht₁, rfl, hD₁, hr₁, hσ₁, ⟨hI₁, hG₁⟩, rfl⟩ := ha
  obtain ⟨W₂, D₂, c₁, c₂, R₂, j₂, σ₂, t₂, h₂, hs₂, ht₂, rfl, hD₂, hr₂, hσ₂, ⟨hI₂, hG₂⟩, rfl⟩ := hb
  have hD := isGluing_glue W₁ W₂
  obtain ⟨R, j, σ, ⟨hj, hji, hjd⟩, hc, ⟨hI, hσM⟩, hpos, hlow, hupp⟩ :=
    exists_seamSimplex_glued hei hD hD₁ hD₂ hr₁ hr₂ hσ₁ hσ₂
  have hmid : σ.graphInf ∩ {z | |z.1.1.2.1 2| < 1 / 2} = p.1.2 0 := by
    rw [hpG, ← hσ₁.2.2.2.2.2]
    ext z
    have hlt : |z.1.1.2.1 2| < 1 / 2 → z.1.1.2.1 2 < 1 / 2 := (le_abs_self _).trans_lt
    exact ⟨fun hz => ⟨(hlow.le ⟨hz.1, hlt hz.2⟩).1, hz.2⟩,
      fun hz => ⟨(hlow.ge ⟨hz.1, hlt hz.2⟩).1, hz.2⟩⟩
  obtain ⟨t, h, htI, htG, hv⟩ := exists_seamVertex_edges hI hσM hc hp hpI hmid
  have e₂ : seamFace (SimplexCategory.δ (2 : Fin 3)) t =
      seamFace (SimplexCategory.δ (2 : Fin 3)) t₁ :=
    seamFace_two_eq htI hI₁ (by rw [htG, hG₁]; exact hlow)
  have e₀ : seamFace (SimplexCategory.δ (0 : Fin 3)) t =
      seamFace (SimplexCategory.δ (0 : Fin 3)) t₂ :=
    seamFace_zero_eq htI hI₂ (by rw [htG, hG₂]; exact hupp)
  obtain ⟨hs, ht⟩ := exists_seamEdge h hv 1
  have hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (t.1.2 0) =
      range fun y => Total.toInf ((j y).1, (j y).2, ExtSimplex.vertex 0) := by
    rw [htG]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨m, -, hm⟩ := exists_of_mem_graphInf (s := univ) (hσM.trans image_univ.symm) hz
      exact ⟨m, hm.symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨_, ⟨⟨(ambientPoint j m, 0), hσM.ge (mem_range_self m), Submodule.zero_mem _⟩, rfl⟩,
        rfl⟩
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {v : EuclideanSpace ℝ (Fin 3) // 0 ≤ v 0})
  have : SecondCountableTopology (glue W₁ W₂).carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) _
  have : CompactSpace (glue W₁ W₂).carrier := (glue W₁ W₂).compactSpace
  obtain ⟨p₁, hp₁, hcl⟩ := exists_seamLongEdge (glue W₁ W₂).orientation hφ hj hji hjd hc htI hsupp
    (fun m => (hpos m).imp fun _ => Exists.imp fun _ hq => ⟨hq.1, fun i => htG.ge (hq.2 i)⟩)
  obtain ⟨ψ, hψ, -, -⟩ := BordismB.Hom.mk_eq_mk_iff.1
    ((hM.symm.trans (BordismB.Hom.mk_comp_mk_eq_of_isGluing hD)))
  refine ⟨_, h.map_loopIndexMap _, hs, ht, p₁, hp₁,
    hcl.of_preserves ψ.contMDiff ψ.bijective hψ, ?_⟩
  exact loopedHom_comp h (hv 0) (hv 1) (hv 2) e₀ rfl e₂ h₂ (h.map_loopIndexMap _) h₁
    hs₂ ht₂ hs ht hs₁ ht₁

end FusionFieldTheory
