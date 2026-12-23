/-
The vectors of two surfaces along a diffeomorphism, and the ends of compared cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.MappingTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.SurfaceVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceMotion

/-!
# Surfaces and bordisms wired to their vectors

An orientation-preserving diffeomorphism between two structured planar surfaces, in any
intervals, gives a planar path of structured surfaces, and the value of its stabilisation, read at
any shifts of the two objects, carries the vector of a class on the one to that of the pull-back
on the other.  At the middle of a seam this gives the clause of transport.  And when two cells
into a surface differ by a morphism of the surface and an isomorphism at the empty end, their
values differ by that morphism and a scalar.

## Main results

* `FusionFieldTheory.exists_planarMotion`: **the vectors along a diffeomorphism.**
* `FusionFieldTheory.exists_transport_seam`: **the transport clause at the middle of a seam.**
* `FusionFieldTheory.exists_eq_smul_of_lower`, `FusionFieldTheory.exists_eq_smul_of_upper`:
  **the values of compared cells.**
-/

open CategoryTheory Module Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

open Stabilise

section Compare

variable {k : Type*} [Field k] {C D : Type*} [Category C] [Category D] [Preadditive C]
  [Linear k C] {one : C} (hend : ∀ f : one ⟶ one, ∃ c : k, f = c • 𝟙 one) (V : D ⥤ C)
  {x u y z : D}

include hend in
/-- **A compared lower cell.** Its value is a multiple of that of the cell followed by the
morphism of the surface. -/
theorem exists_eq_smul_of_lower {a : u ⟶ z} {a₀ : x ⟶ y} {P : y ⟶ z} {α : x ⟶ u} [IsIso α]
    (h : a₀ ≫ P = α ≫ a) (i : V.obj u ≅ one) (i₀ : V.obj x ≅ one) :
    ∃ c : k, i.inv ≫ V.map a = c • ((i₀.inv ≫ V.map a₀) ≫ V.map P) := by
  obtain ⟨c, hc⟩ := hend (i.inv ≫ V.map (inv α) ≫ i₀.hom)
  refine ⟨c, ?_⟩
  rw [← Category.id_comp ((i₀.inv ≫ V.map a₀) ≫ V.map P), ← Linear.smul_comp, ← hc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, h,
    IsIso.inv_hom_id_assoc]

include hend in
/-- **A compared upper cell.** The morphism of the surface followed by its value is a multiple of
the value of the cell. -/
theorem exists_eq_smul_of_upper {b : z ⟶ u} {b₀ : y ⟶ x} {P : y ⟶ z} {α : x ⟶ u} [IsIso α]
    (h : P ≫ b = b₀ ≫ α) (i : V.obj u ≅ one) (i₀ : V.obj x ≅ one) :
    ∃ c : k, V.map P ≫ V.map b ≫ i.hom = c • (V.map b₀ ≫ i₀.hom) := by
  obtain ⟨c, hc⟩ := hend (i₀.inv ≫ V.map α ≫ i.hom)
  refine ⟨c, ?_⟩
  rw [← Category.comp_id (V.map b₀ ≫ i₀.hom), ← Linear.comp_smul, ← hc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, h]

end Compare

section Motion

variable {X X' Q : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
    Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  (hΦ : IsStabilisingIso Φ)
  {D : NUpleSimplicialSpace.{0} 1} (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
  {B : Type} [TopologicalSpace B] {G : Type} [Group G]
  {C : Type*} [Category C] {one : C} (Λ : hoCat D ⥤ C)
  (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
  (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
  (W : PrincipalBundleB G B) [Nonempty W.TotalSpace]
  (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
  {d : ℕ}
  {L L' : ClosedOrientedManifold 2}
  (hL : ∀ y : L.carrier, ∃ c : OpenPartialHomeomorph L.carrier (Fin d → ℝ), y ∈ c.source)
  (hL' : ∀ y : L'.carrier, ∃ c : OpenPartialHomeomorph L'.carrier (Fin d → ℝ), y ∈ c.source)
  {r r' : ℕ} {e : C(L.carrier, (Fin r → ℝ) × (Fin 2 → ℝ))}
  {e' : C(L'.carrier, (Fin r' → ℝ) × (Fin 2 → ℝ))}
  {p p' : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p)
  (hp' : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p')
  {q q' : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  (hpq : (stabiliseLevel hΦ).app (op ⦋0⦌) p = q) (hpq' : (stabiliseLevel hΦ).app (op ⦋0⦌) p' = q')
  (hq : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) q)
  (hq' : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) q')
  (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hei : Function.Injective e)
  (hd : ∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y))
  (he' : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) ∞ e') (hei' : Function.Injective e')
  (hd' : ∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e' y))
  (hI : ∀ y i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (e y).2 i ∧
    (e y).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
  (hI' : ∀ y i, (p'.1.1 i).b 0 (ExtSimplex.vertex 0) < (e' y).2 i ∧
    (e' y).2 i < (p'.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
  (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (surfacePoints e))
  (hsupp' : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p'.1.2 0) = range (surfacePoints e'))
  {g : L.carrier → X} (hg : Continuous g)
  (A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g y))
  (hA : Continuous fun z : L.carrier × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2))
  (hpos : ∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) y)),
    b.orientation = L.orientation.toFun y → ∃ w : PositiveFrame φ, ∀ i,
      (⟨g y, A y (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨w.proj, w.vec i⟩)
  (hmem : ∀ y v, ((Total.toInf ((e y).1, (e y).2, ExtSimplex.vertex (0 : Fin 1)),
      extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y v)),
    (⟨g y, A y (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y v)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0)
  {g' : L'.carrier → X} (hg' : Continuous g')
  (A' : ∀ y, ((Fin r' → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g' y))
  (hA' : Continuous fun z : L'.carrier × ((Fin r' → ℝ) × (Fin 2 → ℝ)) =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g' z.1) (A' z.1 z.2))
  (hpos' : ∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) y)),
    b.orientation = L'.orientation.toFun y → ∃ w : PositiveFrame φ, ∀ i,
      (⟨g' y, A' y (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e' y
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨w.proj, w.vec i⟩)
  (hmem' : ∀ y v, ((Total.toInf ((e' y).1, (e' y).2, ExtSimplex.vertex (0 : Fin 1)),
      extendZeroProd r' 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e' y v)),
    (⟨g' y, A' y (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e' y v)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p'.1.2 0)
  {x x' : hoCat (closedCells 2 (n := 1) (oriented E'))}
  (s : hoCat.mk (surfaceObj q hq) ≅ x) (s' : hoCat.mk (surfaceObj q' hq') ≅ x')
  (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hf : L.orientation.Preserves L'.orientation f)

include hv hφ he hei hd he' hei' hd' hI hI' hg hA hpos hmem hg' hA' hpos' hmem' hf in
/-- **The vectors along a diffeomorphism.** See the module's doc. -/
theorem exists_planarMotion :
    ∃ (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
      (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
      (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p)
      (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p'),
      ∀ P, surfaceVector hΦ Z hp hpq hq s Λ v W hW hL hei hsupp P ≫
          (hoCat.map Z ⋙ Λ).map (shiftedPathHom hΦ hp hp' hpq hpq' hq hq' σ hσ s s' hσ₀ hσ₁) =
        surfaceVector hΦ Z hp' hpq' hq' s' Λ v W hW hL' hei' hsupp'
          (classPullback (f.toHomeomorph.symm : C(L'.carrier, L.carrier)) P) := by
  obtain ⟨σ, R, H, gH, AH, hσ, hσ₀, hσ₁, -, -, -, -, -, -, -, -, -, -, -, -, Φ₁, hinj, hrange,
      htime, hΦ₀, hΦ₁⟩ := exists_surfaceMotion hφ he hei hd he' hei' hd' (p := p) (p' := p') hI hI'
    hsupp hsupp' hg A hA hpos hmem hg' A' hA' hpos' hmem' f hf
  exact ⟨σ, hσ, hσ₀, hσ₁, fun P => surfaceVector_comp_shift hΦ Z hp hp' hpq hpq' hq hq' σ hσ s s'
    hσ₀ hσ₁ Λ v hv W hW hL hei hsupp hL' hei' hsupp' f.toHomeomorph Φ₁ hinj hrange htime hΦ₀ hΦ₁ P⟩

end Motion

section Seam

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E} {pr' : Q' → X'}
  {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
    Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
  (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
  (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
  {D : NUpleSimplicialSpace.{0} 1} (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
  {B : Type} [TopologicalSpace B] {G : Type} [Group G]
  {C : Type*} [Category C] {one : C} (Λ : hoCat D ⥤ C)
  (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
  (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
  (W : PrincipalBundleB G B) [Nonempty W.TotalSpace]
  (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
  {d : ℕ}
  {L : ClosedOrientedManifold 2}
  (hL : ∀ y : L.carrier, ∃ c : OpenPartialHomeomorph L.carrier (Fin d → ℝ), y ∈ c.source)
  {r : ℕ} {e : C(L.carrier, (Fin r → ℝ) × (Fin 2 → ℝ))}
  {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {g : L.carrier → X'} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g y)}
  {m : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  {τ : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
  (h : IsPlanarSeam Φ φ φ' L.orientation e p g A m τ)
  (hm : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) m)

include hv hφ hφ' hframe in
/-- **The transport clause at the middle of a seam**, for the lower cells at the surface. -/
theorem exists_transport_seam
    (i : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (unitObject (oriented E') (seamUnit E' 0))) ≅ one)
    (a : (ClosedOrientedManifold.empty 2 ⟶ L) →
      (hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶ hoCat.mk (surfaceObj m hm)))
    (ha : ∀ f, IsLowerCell (x := surfaceObj m hm) φ' e g A f (a f))
    (f : ClosedOrientedManifold.empty 2 ⟶ L)
    (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hψ : L.orientation.Preserves L.orientation ψ) :
    ∃ T : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj m hm)) ⟶
        (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj m hm)),
      (∀ P, surfaceVector hΦ Z h.hasUnitFaces_planar rfl
            (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) (asIso (shiftHom hΦ h hm))
            Λ v W hW hL h.1.2.1 h.2.1.2 P ≫ T =
        surfaceVector hΦ Z h.hasUnitFaces_planar rfl
          (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) (asIso (shiftHom hΦ h hm))
          Λ v W hW hL h.1.2.1 h.2.1.2
          (classPullback (ContinuousMap.mk ψ.symm ψ.symm.continuous) P)) ∧
      i.inv ≫ (hoCat.map Z ⋙ Λ).map (a (f ≫ (ClosedOrientedManifold.isoOfDiffeo ψ hψ).hom)) =
        (i.inv ≫ (hoCat.map Z ⋙ Λ).map (a f)) ≫ T :=
  exists_transport_stabilised hΦ Z h.hasUnitFaces_planar rfl
    (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) (asIso (shiftHom hΦ h hm))
    Λ v hv W hW hL h.1.2.1 h.2.1.2 i a f
    (exists_planarSeam_transport hΦ hφ hφ' hframe h hm a ha f) ψ hψ

end Seam

end FusionFieldTheory
