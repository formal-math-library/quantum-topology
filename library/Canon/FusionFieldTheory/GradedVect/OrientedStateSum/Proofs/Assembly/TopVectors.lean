/-
The vectors of bundles on the end of a handlebody from those on a surface in space.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.SurfaceWiring

/-!
# The vectors at the top level

Let a structured planar surface, shifted to a chosen object, be carried by a diffeomorphism that
preserves the orientations to a surface at the middle of a seam. The shifted path of a motion
along this diffeomorphism is an isomorphism of the objects which carries the vectors of the first
surface to those of the second, and the latter obey the clause of transport. In particular, if the
first object has the value of the unit and one of its vectors is not zero, the same holds of the
second: the inputs of the clause of the handlebodies at genus zero.

## Main results

* `FusionFieldTheory.exists_topVectors`: **the vectors at the top level.**
* `FusionFieldTheory.exists_sphereVectors`: the unit and a non-zero vector at the end of a ball.
-/

open CategoryTheory Module Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

open Stabilise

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
  {S L : ClosedOrientedManifold 2}
  (hS : ∀ y : S.carrier, ∃ c : OpenPartialHomeomorph S.carrier (Fin d → ℝ), y ∈ c.source)
  (hL : ∀ y : L.carrier, ∃ c : OpenPartialHomeomorph L.carrier (Fin d → ℝ), y ∈ c.source)
  -- the surface in space, shifted to an object
  {rS : ℕ} {eS : C(S.carrier, (Fin rS → ℝ) × (Fin 2 → ℝ))}
  {pS : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  (hpS : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) pS)
  {qS : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  (hpqS : (stabiliseLevel hΦ).app (op ⦋0⦌) pS = qS)
  (hqS : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) qS)
  (heS : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin rS → ℝ) × (Fin 2 → ℝ)) ∞ eS)
  (hiS : Function.Injective eS)
  (hdS : ∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin rS → ℝ) × (Fin 2 → ℝ)) eS y))
  (hIS : ∀ y i, (pS.1.1 i).b 0 (ExtSimplex.vertex 0) < (eS y).2 i ∧
    (eS y).2 i < (pS.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
  (hsuppS : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (pS.1.2 0) = range (surfacePoints eS))
  {gS : S.carrier → X} (hgS : Continuous gS)
  (AS : ∀ y, ((Fin rS → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (gS y))
  (hAS : Continuous fun z : S.carrier × ((Fin rS → ℝ) × (Fin 2 → ℝ)) =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (gS z.1) (AS z.1 z.2))
  (hposS : ∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡 2) y)), b.orientation = S.orientation.toFun y →
    ∃ w : PositiveFrame φ, ∀ i,
      (⟨gS y, AS y (mfderiv (𝓡 2) 𝓘(ℝ, (Fin rS → ℝ) × (Fin 2 → ℝ)) eS y
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨w.proj, w.vec i⟩)
  (hmemS : ∀ y w, ((Total.toInf ((eS y).1, (eS y).2, ExtSimplex.vertex (0 : Fin 1)),
      extendZeroProd rS 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin rS → ℝ) × (Fin 2 → ℝ)) eS y w)),
    (⟨gS y, AS y (mfderiv (𝓡 2) 𝓘(ℝ, (Fin rS → ℝ) × (Fin 2 → ℝ)) eS y w)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ pS.1.2 0)
  {x : hoCat (closedCells 2 (n := 1) (oriented E'))}
  (sS : hoCat.mk (surfaceObj qS hqS) ≅ x)
  -- the surface at the middle of a seam
  {r : ℕ} {e : C(L.carrier, (Fin r → ℝ) × (Fin 2 → ℝ))}
  {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {g : L.carrier → X'} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g y)}
  {m : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  {τ : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
  (h : IsPlanarSeam Φ φ φ' L.orientation e p g A m τ)
  (hm : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) m)
  (γ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
  (hγ : S.orientation.Preserves L.orientation γ)

include hv hφ hφ' hframe heS hiS hdS hIS hgS hAS hposS hmemS hγ in
/-- **The vectors at the top level.** See the module's doc. -/
theorem exists_topVectors
    (i : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (unitObject (oriented E') (seamUnit E' 0))) ≅ one)
    (a : (ClosedOrientedManifold.empty 2 ⟶ L) →
      (hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶ hoCat.mk (surfaceObj m hm)))
    (ha : ∀ f, IsLowerCell (x := surfaceObj m hm) φ' e g A f (a f)) :
    ∃ (P₀ : x ≅ hoCat.mk (surfaceObj m hm))
      (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
      (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
      (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = pS)
      (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p)
      (R : ℕ) (H : (Fin 1 → ℝ) → S.carrier → (Fin R → ℝ) × (Fin 2 → ℝ))
      (gH : (Fin 1 → ℝ) × S.carrier → X)
      (AH : ∀ q, ((Fin R → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (gH q)),
      P₀.hom = shiftedPathHom hΦ hpS h.hasUnitFaces_planar hpqS rfl hqS
        (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σ hσ sS (asIso (shiftHom hΦ h hm))
        hσ₀ hσ₁ ∧
      (SSet.yonedaEquiv σ).1.2 0 = surfaceGraph H gH AH ∧
      (SSet.yonedaEquiv σ).1.1 = (fun l => plateauIntervals (pS.1.1 l) (p.1.1 l)) ∧
      ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) ∞
        (fun q : (Fin 1 → ℝ) × S.carrier => H q.1 q.2) ∧
      (∀ t, Function.Injective (H t)) ∧
      (∀ t y i, ((SSet.yonedaEquiv σ).1.1 i).b 0 (timePoint t) < (H t y).2 i ∧
        (H t y).2 i < ((SSet.yonedaEquiv σ).1.1 i).a (Fin.last _) (timePoint t)) ∧
      (∀ t y, ∃ c ∈ Icc (0 : ℝ) 1, (H t y).2 = (1 - c) • (eS y).2) ∧
      (∀ y, extendZeroProd R 2 (H (fun _ => 0) y) = extendZeroProd rS 2 (eS y)) ∧
      (∀ y, extendZeroProd R 2 (H (fun _ => 1) y) = extendZeroProd r 2 (e (γ y))) ∧
      Continuous gH ∧
      Continuous (fun z : ((Fin 1 → ℝ) × S.carrier) × ((Fin R → ℝ) × (Fin 2 → ℝ)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (gH z.1) (AH z.1 z.2)) ∧
      (∀ t y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) y)),
        b.orientation = S.orientation.toFun y → ∃ w : PositiveFrame φ, ∀ l,
          (⟨gH (t, y), AH (t, y) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H t) y
            (b (Fin.cast finrank_euclideanSpace_fin.symm l)))⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨w.proj, w.vec l⟩) ∧
      (∀ P, surfaceVector hΦ Z hpS hpqS hqS sS Λ v W hW hS hiS hsuppS P ≫
          (hoCat.map Z ⋙ Λ).map P₀.hom =
        surfaceVector hΦ Z h.hasUnitFaces_planar rfl
          (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) (asIso (shiftHom hΦ h hm))
          Λ v W hW hL h.1.2.1 h.2.1.2
          (classPullback (γ.toHomeomorph.symm : C(L.carrier, S.carrier)) P)) ∧
      ∀ (f : ClosedOrientedManifold.empty 2 ⟶ L) (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
        (hψ : L.orientation.Preserves L.orientation ψ),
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
            (i.inv ≫ (hoCat.map Z ⋙ Λ).map (a f)) ≫ T := by
  obtain ⟨⟨he, hei, hd, he0⟩, ⟨hI, hsupp⟩, ⟨g₀, A₀, hg₀, hA₀, hpos₀, hmem₀, -⟩, -⟩ := id h
  obtain ⟨σ, R, H, gH, AH, hσ, hσ₀, hσ₁, hG, hH, hHi, -, hσI, hbtw, hH2, hH₀, hH₁, hgH, hAH, hpos,
      Φ₁, hinj, hrange, htime, hΦ₀, hΦ₁⟩ :=
    exists_surfaceMotion hφ heS hiS hdS he hei hd (p := pS) (p' := p) hIS
      (fun y l => hI ▸ between_planarSeamIntervals (he0 y) l) hsuppS hsupp hgS AS hAS hposS hmemS
      hg₀ A₀ hA₀ hpos₀ hmem₀ γ hγ
  have := isIso_shiftedPathHom hΦ hpS h.hasUnitFaces_planar hpqS rfl hqS
    (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σ hσ sS (asIso (shiftHom hΦ h hm))
    hσ₀ hσ₁
  exact ⟨asIso (shiftedPathHom hΦ hpS h.hasUnitFaces_planar hpqS rfl hqS
      (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σ hσ sS (asIso (shiftHom hΦ h hm))
      hσ₀ hσ₁), σ, hσ, hσ₀, hσ₁, R, H, gH, AH, rfl, hG, hσI, hH, hHi, hbtw,
    fun t y => (hH2 t y).imp fun c hc => ⟨hc.1, by rw [hc.2, he0, smul_zero, add_zero]⟩,
    fun y => (hH₀ _ (by norm_num) y).1, fun y => (hH₁ _ (by norm_num) y).1, hgH, hAH, hpos,
    surfaceVector_comp_shift hΦ Z hpS h.hasUnitFaces_planar hpqS rfl hqS
      (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σ hσ sS (asIso (shiftHom hΦ h hm))
      hσ₀ hσ₁ Λ v hv W hW hS hiS hsuppS hL hei hsupp γ.toHomeomorph Φ₁
      hinj hrange htime hΦ₀ hΦ₁,
    exists_transport_seam hφ hφ' hΦ hframe Z Λ v hv W hW hL h hm i a ha⟩

include hv hφ hφ' hframe hL heS hiS hdS hIS hgS hAS hposS hmemS h hγ in
/-- **The end of a ball.** If the object of the surface in space has the value of the unit and
one of its vectors is not zero, so it is at the middle of the seam, with the clause of
transport. -/
theorem exists_sphereVectors [Limits.HasZeroMorphisms C]
    (i : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (unitObject (oriented E') (seamUnit E' 0))) ≅ one)
    (a : (ClosedOrientedManifold.empty 2 ⟶ L) →
      (hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶ hoCat.mk (surfaceObj m hm)))
    (ha : ∀ f, IsLowerCell (x := surfaceObj m hm) φ' e g A f (a f))
    (iS : (hoCat.map Z ⋙ Λ).obj x ≅ one)
    (hne : ∃ P,
      surfaceVector hΦ Z hpS hpqS hqS sS Λ v W hW hS hiS hsuppS P ≠ 0) :
    ∃ (_ : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj m hm)) ≅ one)
      (bL : BundleClass G L.carrier →
        (one ⟶ (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj m hm)))),
      (∃ P, bL P ≠ 0) ∧
      ∀ (f : ClosedOrientedManifold.empty 2 ⟶ L) (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
        (hψ : L.orientation.Preserves L.orientation ψ),
        ∃ T : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj m hm)) ⟶
            (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj m hm)),
          (∀ P, bL P ≫ T = bL (classPullback (ContinuousMap.mk ψ.symm ψ.symm.continuous) P)) ∧
          i.inv ≫ (hoCat.map Z ⋙ Λ).map (a (f ≫ (ClosedOrientedManifold.isoOfDiffeo ψ hψ).hom)) =
            (i.inv ≫ (hoCat.map Z ⋙ Λ).map (a f)) ≫ T := by
  obtain ⟨P₀, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hvec, hT⟩ :=
    exists_topVectors hφ hφ' hΦ hframe Z Λ v hv W hW hS hL hpS hpqS hqS
      heS hiS hdS hIS hsuppS hgS AS hAS hposS hmemS sS h hm γ hγ i a ha
  obtain ⟨P, hP⟩ := hne
  let T₀ := (hoCat.map Z ⋙ Λ).mapIso P₀
  exact ⟨T₀.symm ≪≫ iS, _, ⟨_, fun h0 => hP (by
    rw [← cancel_mono T₀.hom]
    exact (hvec P).trans (h0.trans Limits.zero_comp.symm))⟩, hT⟩

end FusionFieldTheory
