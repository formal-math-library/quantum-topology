/-
Seam simplices of the doubles of bordisms and their gluings.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Reverse
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.GluedVertex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamVertex
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.FusionFieldTheory.Closed.GluingHeight
import Canon.Lemmas.FusionFieldTheory.Closed.HalfTransfer

/-!
# Seam simplices of bordisms

A bordism out of or into the empty manifold is a half of its double, and the double cut at the
seam is a seam simplex that near the seam is the product of the framed surface. For a bordism
into a surface and one out of it the two halves glue to a seam simplex of their gluing.

## Main definitions and results

* `FusionFieldTheory.IsSeamSimplex`: a closed manifold with a seam simplex.
* `FusionFieldTheory.exists_framedSurface`: every surface has a framed embedding in height zero.
* `FusionFieldTheory.exists_seamSimplex_left`, `FusionFieldTheory.exists_seamSimplex_right`: the
  simplices of the doubles.
* `FusionFieldTheory.exists_seamSimplex_glued`: their gluing.
-/

open Bundle Module Set Function CategoryTheory Simplicial HigherBord HigherCat BordismB
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The simplex `σ` is the oriented manifold `M`, embedded by `j` with the coordinates `0`, `0`
and a height, which is the first coordinate on the band of `β`; up to the height five eighths its
structure on the band, and over the middle interval the whole of it, is that of the product of the
surface embedded by `e` and framed by `(g, A)`. -/
def IsSeamSimplex (φ : Q → OrthonormalFrameB 3 E) (o : Manifold.Orientation (𝓡∂ 3) M) {r : ℕ}
    (e : S → (Fin r → ℝ) × (Fin 2 → ℝ)) (g : S → X)
    (A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)) (β : ℝ × S → M) {R : ℕ}
    (j : M → (Fin R → ℝ) × (Fin 3 → ℝ))
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0) : Prop :=
  (ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j ∧ Function.Injective j ∧
    ∀ x, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j x)) ∧
  (∀ x, (j x).2 0 = 0 ∧ (j x).2 1 = 0 ∧ |(j x).2 2| < 4) ∧
  (σ.I = seamIntervals ∧ σ.M = range (ambientPoint j)) ∧
  (∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) m))
      (q : Q), b.orientation = o.toFun m ∧
    ∀ i, (((ambientPoint j m).toInf, extendZeroProd R 3
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m (b i))),
        (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ.graphInf) ∧
  ((∀ p : ℝ × S, |p.1| ≤ 1 → (j (β p)).2 2 = p.1) ∧
    (∀ x, |(j x).2 2| < 1 → ∃ p : ℝ × S, |p.1| < 1 ∧ β p = x) ∧
    (∀ p : ℝ × S, |p.1| ≤ 3 / 4 →
      extendZeroProd R 3 (j (β p)) = extendZeroProd r 3 (withHeight r (e p.2, p.1))) ∧
    ∀ p : ℝ × S, |p.1| ≤ 5 / 8 → ∀ (s : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      (((ambientPoint j (β p)).toInf, extendZeroProd r 3 (withHeight r
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, s))),
        (⟨g p.2, A p.2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, s)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ.graphInf) ∧
  σ.graphInf ∩ {z | |z.1.1.2.1 2| < 1 / 2} =
    productGraph (l := 0) (fun _ => e) seamSurfaceIntervals (fun q => g q.2.1) fun q => A q.2.1

omit [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M] in
/-- On the band the height is regular. -/
theorem exists_mfderiv_height_ne_zero {β : ℝ × S → M}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β) {R : ℕ}
    {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j)
    (hband : ∀ p : ℝ × S, |p.1| ≤ 1 → (j (β p)).2 2 = p.1) {p : ℝ × S} (hp : |p.1| < 1) :
    ∃ v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j (β p) v).2 2 ≠ 0 := by
  let ρ : (Fin R → ℝ) × (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.snd ℝ _ _)
  have he : (ρ ∘ (j ∘ β)) =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds hp] with q hq
    exact hband q hq.le
  have hjb : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ))
      (j ∘ β) p :=
    (hj.mdifferentiableAt (by simp)).comp p ((hβ p).mdifferentiableAt (by simp))
  refine ⟨mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))), ?_⟩
  have h1 : (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (ρ ∘ (j ∘ β)) p
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) : ℝ) = 1 := by
    rw [he.mfderiv_eq, mfderiv_fst]
    rfl
  refine ne_of_eq_of_ne (Eq.trans ?_ ((mfderiv_linear_comp ρ hjb _).symm.trans h1)) one_ne_zero
  exact congrArg ρ (DFunLike.congr_fun (mfderiv_comp p (hj.mdifferentiableAt (by simp))
    ((hβ p).mdifferentiableAt (by simp))) _).symm

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)

include hφ in
omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- **Every closed oriented surface has a framed embedding in height zero.** -/
theorem exists_framedSurface [T2Space S] [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S) :
    ∃ (r : ℕ) (e : S → (Fin r → ℝ) × (Fin 2 → ℝ)) (g : S → X)
      (A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)),
      ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e ∧ Function.Injective e ∧
      (∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y)) ∧
      (∀ y, (e y).2 = 0) ∧ IsFraming φ o e g A := by
  obtain ⟨r, f, hf, hemb, hdf⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S)
  let Λ : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap.prod 0
  have hΛ : Function.Injective Λ := fun a b h =>
    (EuclideanSpace.equiv (Fin r) ℝ).injective (congrArg Prod.fst h)
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ (Λ ∘ f) := Λ.contMDiff.comp hf
  have hd : ∀ y,
      Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (Λ ∘ f) y) := fun y =>
    injective_mfderiv_linear_comp Λ hΛ (hf.mdifferentiableAt (by simp)) (hdf y)
  obtain ⟨g, A, hA⟩ := exists_isFraming hφ o he hd
  exact ⟨r, Λ ∘ f, g, A, he, hΛ.comp hemb.injective, hd, fun _ => rfl, hA⟩

variable {L : ClosedOrientedManifold 2} {r : ℕ} {e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
  (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hei : Function.Injective e)
  (hde : ∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y))
  (he0 : ∀ y, (e y).2 = 0) {g : L.carrier → X}
  {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
  (hA : IsFraming φ L.orientation e g A)

include hφ he hei hde he0 hA in
/-- **A gluing cut at its seam.** -/
theorem exists_seamSimplex_of_isGluing {W₁ : BordismB (ClosedOrientedManifold.empty 2) L}
    {W₂ : BordismB L (ClosedOrientedManifold.empty 2)}
    {D : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {a₁ : W₁.carrier → D.carrier} {a₂ : W₂.carrier → D.carrier} (h : IsGluing W₁ W₂ D a₁ a₂) :
    ∃ (R : ℕ) (j : D.carrier → (Fin R → ℝ) × (Fin 3 → ℝ))
      (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0),
      range a₁ = {x | (j x).2 2 ≤ 0} ∧ range a₂ = {x | 0 ≤ (j x).2 2} ∧
      IsSeamSimplex φ D.orientation e g A (bicollar W₁ W₂ a₁ a₂) j σ := by
  obtain ⟨f, hf, -, h₁, h₂, hband, hlt, honly⟩ := exists_height_of_isGluing h
  obtain ⟨R, j, σ, hR, hj, hji, hjd, hjc, hjb, hI, hM, hp, hw, hG⟩ :=
    exists_seamStrSimplex hφ D.orientation L.orientation h.isLocalDiffeomorph_bicollar
      h.injective_bicollar (exists_positive_basis_bicollar h) hf hband honly hlt he hei hde he0 hA
  have hfj : ∀ x, (j x).2 2 = f x := fun x => by simp [hjc x]
  refine ⟨R, j, σ, ?_, ?_, ⟨hj, hji, hjd⟩, fun x => ?_, ⟨hI, hM⟩, hp,
    ⟨fun p hp => (hfj _).trans (hband p hp), fun x hx => honly x (hfj x ▸ hx), fun p hp => ?_,
      fun p hp s u => ?_⟩, hG⟩
  · simpa only [hfj] using h₁
  · simpa only [hfj] using h₂
  · exact ⟨by simp [hjc x], by simp [hjc x], hfj x ▸ hlt x⟩
  · rw [hjb p hp, extendZeroProd_padProd hR]
  · rw [← extendZeroProd_padProd hR 3]
    exact hw p hp s u

include hφ he hei hde he0 hA in
/-- **The lower half of the double.** -/
theorem exists_seamSimplex_left (W : BordismB (ClosedOrientedManifold.empty 2) L) :
    ∃ (D : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
      (a₁ : W.carrier → D.carrier) (a₂ : W.reverse.carrier → D.carrier) (R : ℕ)
      (j : D.carrier → (Fin R → ℝ) × (Fin 3 → ℝ))
      (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0),
      IsGluing W W.reverse D a₁ a₂ ∧ range a₁ = {x | (j x).2 2 ≤ 0} ∧
      IsSeamSimplex φ D.orientation e g A (bicollar W W.reverse a₁ a₂) j σ :=
  have ⟨R, j, σ, h₁, _, hσ⟩ :=
    exists_seamSimplex_of_isGluing hφ he hei hde he0 hA (isGluing_glue W W.reverse)
  ⟨_, _, _, R, j, σ, isGluing_glue W W.reverse, h₁, hσ⟩

include hφ he hei hde he0 hA in
/-- **The upper half of the double.** -/
theorem exists_seamSimplex_right (W : BordismB L (ClosedOrientedManifold.empty 2)) :
    ∃ (D : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
      (a₁ : W.reverse.carrier → D.carrier) (a₂ : W.carrier → D.carrier) (R : ℕ)
      (j : D.carrier → (Fin R → ℝ) × (Fin 3 → ℝ))
      (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0),
      IsGluing W.reverse W D a₁ a₂ ∧ range a₂ = {x | 0 ≤ (j x).2 2} ∧
      IsSeamSimplex φ D.orientation e g A (bicollar W.reverse W a₁ a₂) j σ :=
  have ⟨R, j, σ, _, h₂, hσ⟩ :=
    exists_seamSimplex_of_isGluing hφ he hei hde he0 hA (isGluing_glue W.reverse W)
  ⟨_, _, _, R, j, σ, isGluing_glue W.reverse W, h₂, hσ⟩

omit [MulAction (Matrix.rotationGroup 3) Q] [TopologicalSpace Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
include hei in
/-- **The halves glue.** The seam simplices of the doubles of two bordisms give one of their
gluing, with the same halves. -/
theorem exists_seamSimplex_glued {W₁ : BordismB (ClosedOrientedManifold.empty 2) L}
    {W₂ : BordismB L (ClosedOrientedManifold.empty 2)}
    {D D₁ D₂ : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {a₁ : W₁.carrier → D.carrier} {a₂ : W₂.carrier → D.carrier} (h : IsGluing W₁ W₂ D a₁ a₂)
    {b₁ : W₁.carrier → D₁.carrier} {b₂ : W₁.reverse.carrier → D₁.carrier}
    (h₁ : IsGluing W₁ W₁.reverse D₁ b₁ b₂)
    {c₁ : W₂.reverse.carrier → D₂.carrier} {c₂ : W₂.carrier → D₂.carrier}
    (h₂ : IsGluing W₂.reverse W₂ D₂ c₁ c₂)
    {R₁ R₂ : ℕ} {j₁ : D₁.carrier → (Fin R₁ → ℝ) × (Fin 3 → ℝ)}
    {j₂ : D₂.carrier → (Fin R₂ → ℝ) × (Fin 3 → ℝ)}
    {σ₁ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R₁ 3 3 seamSteps 0}
    {σ₂ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R₂ 3 3 seamSteps 0}
    (hr₁ : range b₁ = {x | (j₁ x).2 2 ≤ 0}) (hr₂ : range c₂ = {x | 0 ≤ (j₂ x).2 2})
    (hσ₁ : IsSeamSimplex φ D₁.orientation e g A (bicollar W₁ W₁.reverse b₁ b₂) j₁ σ₁)
    (hσ₂ : IsSeamSimplex φ D₂.orientation e g A (bicollar W₂.reverse W₂ c₁ c₂) j₂ σ₂) :
    ∃ (R : ℕ) (j : D.carrier → (Fin R → ℝ) × (Fin 3 → ℝ))
      (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0),
      (ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j ∧ Function.Injective j ∧
        ∀ x, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j x)) ∧
      (∀ x, (j x).2 0 = 0 ∧ (j x).2 1 = 0 ∧ |(j x).2 2| < 4) ∧
      (σ.I = seamIntervals ∧ σ.M = range (ambientPoint j)) ∧
      (∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
          (TangentSpace (𝓡∂ 3) m)) (q : Q), b.orientation = D.orientation.toFun m ∧
        ∀ i, (((ambientPoint j m).toInf, extendZeroProd R 3
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m (b i))),
            (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ.graphInf) ∧
      σ.graphInf ∩ {z | z.1.1.2.1 2 < 1 / 2} = σ₁.graphInf ∩ {z | z.1.1.2.1 2 < 1 / 2} ∧
      σ.graphInf ∩ {z | -(1 / 2) < z.1.1.2.1 2} =
        σ₂.graphInf ∩ {z | -(1 / 2) < z.1.1.2.1 2} := by
  obtain ⟨⟨hj₁, hi₁, hd₁⟩, hc₁, ⟨hI₁, hM₁⟩, hp₁, ⟨hb₁, ho₁, he₁, -⟩, hG₁⟩ := hσ₁
  obtain ⟨⟨hj₂, hi₂, hd₂⟩, hc₂, ⟨hI₂, hM₂⟩, hp₂, ⟨hb₂, ho₂, he₂, -⟩, hG₂⟩ := hσ₂
  obtain ⟨T₁, T₂, hT₁, hT₂, hTi₁, hTi₂, hcov, hiff⟩ :=
    exists_halves h h₁ h₂ hr₁ hb₁ ho₁ hr₂ hb₂ ho₂
  have hreg : ∀ {D' : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
      {R' : ℕ} {j' : D'.carrier → (Fin R' → ℝ) × (Fin 3 → ℝ)} {β : ℝ × L.carrier → D'.carrier},
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β →
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) ∞ j' →
      (∀ p : ℝ × L.carrier, |p.1| ≤ 1 → (j' (β p)).2 2 = p.1) →
      (∀ x, |(j' x).2 2| < 1 → ∃ p : ℝ × L.carrier, |p.1| < 1 ∧ β p = x) →
      ∀ x, |(j' x).2 2| ≤ 1 / 2 → ∃ v,
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j' x v).2 2 ≠ 0 := by
    intro D' R' j' β hβ hj' hb ho x hx
    obtain ⟨p, hp, rfl⟩ := ho x (lt_of_le_of_lt hx (by norm_num))
    exact exists_mfderiv_height_ne_zero hβ hj' hb hp
  have hiff' : ∀ x y, (j₁ x).2 2 < 1 / 2 → -(1 / 2) < (j₂ y).2 2 →
      (T₁ x = T₂ y ↔ extendZeroProd R₁ 3 (j₁ x) = extendZeroProd R₂ 3 (j₂ y)) := by
    refine fun x y hx hy => (hiff x y hx hy).trans ⟨?_, fun he' => ?_⟩
    · rintro ⟨p, hp, rfl, rfl⟩
      rw [he₁ p (hp.le.trans (by norm_num)), he₂ p (hp.le.trans (by norm_num))]
    · have h2 : (j₁ x).2 2 = (j₂ y).2 2 := congrArg (fun w => w.2 2) he'
      obtain ⟨p, hp, rfl⟩ := ho₁ x (abs_lt.2 ⟨by linarith, by linarith⟩)
      obtain ⟨q, hq, rfl⟩ := ho₂ y (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [hb₁ p hp.le, hb₂ q hq.le] at h2
      rw [hb₁ p hp.le] at hx
      rw [hb₂ q hq.le] at hy
      have hp' : |p.1| < 1 / 2 := abs_lt.2 ⟨by linarith, hx⟩
      rw [he₁ p (hp'.le.trans (by norm_num)),
        he₂ q (by rw [← h2]; exact hp'.le.trans (by norm_num))] at he'
      obtain ⟨h4, h5⟩ := Prod.mk.inj (withHeight_injective (extendZeroProd_injective r 3 he'))
      obtain rfl : p = q := Prod.ext h5 (hei h4)
      exact ⟨p, hp', rfl, rfl⟩
  obtain ⟨R, j, σ, hj, hji, hjd, hjc, hI, hM, hp, hlow, hupp⟩ :=
    exists_gluedStrSimplex hj₁ hj₂ hi₁ hi₂ hd₁ hd₂ hc₁ hc₂
      (hreg h₁.isLocalDiffeomorph_bicollar hj₁ hb₁ ho₁)
      (hreg h₂.isLocalDiffeomorph_bicollar hj₂ hb₂ ho₂)
      σ₁ σ₂ hI₁ hI₂ hM₁ hM₂ hp₁ hp₂ hT₁ hT₂ hTi₁ hTi₂ hcov hiff' (hG₁.trans hG₂.symm)
  exact ⟨R, j, σ, ⟨hj, hji, hjd⟩, hjc, ⟨hI, hM⟩, hp, hlow, hupp⟩

end FusionFieldTheory
