/-
The clause of the handlebodies from the steps of the towers.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.GenusPositive
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.MeridianEnds
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.TopLevel
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelImmersion

/-!
# The clause of the handlebodies from the steps of the towers

A realised handlebody lies in space onto the points below the tower of the standard order and
below that of every order which cuts a given hole last.  So, when the lowest level of the tower
has the value of the unit and no zero vector, its steps act on the vectors of the tuples as the
handles do, and the first step from the top of a tower that cuts a hole last kills the colours
that do not contract its meridian, the cells of the bordism and of its reverse are those of the
vectors of the classes that extend over it.

## Main results

* `FusionFieldTheory.exists_meridianFactor`: **the zeros at a meridian.**
* `FusionFieldTheory.exists_handleVectors_of_seam`: **the clause of the handlebodies.**
-/

open CategoryTheory Module Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
  Set
open Surface.StandardModel (carrier radius radius_pos)
open FusionFieldTheory.Handles.Tower (height halfWidth levelIndex levelIndex_mono rev_levelIndex_le
  levelPlace levelVector SlabMargins LevelChains)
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
  {D : NUpleSimplicialSpace.{0} 1} {G : Type} [Group G] [Fintype G] {B : Type}
  [TopologicalSpace B] {k : Type} [Field k] [CharZero k]
  {C : Type*} [Category C] [Preadditive C] [Linear k C] {one : C}

omit [Fintype G] [CharZero k] in
/-- **The zeros at a meridian.** See the module's doc. -/
theorem exists_meridianFactor
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (Z : closedCells 2 (n := 1) (oriented E') ⟶ D) (Λ : hoCat D ⥤ C)
    (hend : ∀ f : one ⟶ one, ∃ c : k, f = c • 𝟙 one)
    (i : ∀ d, (hoCat.map Z ⋙ Λ).obj (hoCat.mk (unitObject (oriented E') d)) ≅ one)
    (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
    (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    -- the middle of the seam
    {L : ClosedOrientedManifold 2} {r : ℕ} {eL : C(L.carrier, (Fin r → ℝ) × (Fin 2 → ℝ))}
    {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {gL : L.carrier → X'} {AL : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (gL y)}
    {m : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {τ : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (h : IsPlanarSeam Φ φ φ' L.orientation eL p gL AL m τ)
    (hm : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) m)
    (lower : (ClosedOrientedManifold.empty 2 ⟶ L) →
      (hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶ hoCat.mk (surfaceObj m hm)))
    (hlower : ∀ f, IsLowerCell (x := surfaceObj m hm) φ' eL gL AL f (lower f))
    {W : BordismB (ClosedOrientedManifold.empty 2) L}
    {bW : hoCat.mk (surfaceObj m hm) ⟶ hoCat.mk (unitObject (oriented E') (seamUnit E' 2))}
    (hbW : IsUpperCell (x := surfaceObj m hm) φ' eL gL AL (Hom.mk W.reverse) bW)
    -- the bordism in space
    {g : ℕ} {Φ₁ : W.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΦ₁ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ₁) (hΦi : Function.Injective Φ₁)
    (hΦd : ∀ w, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ₁ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ₁ w)
    (hΦr : range Φ₁ = smoothHandlebody g) (hΦend : ∀ y, Φ₁ (W.outEnd y) ∈ carrier g)
    {s : carrier g ≃ₜ L.carrier} (hs : ∀ q : carrier g, Φ₁ (W.outEnd (s q)) = q)
    -- the vectors of the main tower
    {S₀ : Type} [TopologicalSpace S₀] {x₀ : hoCat (closedCells 2 (n := 1) (oriented E'))}
    (σ₀ : S₀ ≃ₜ carrier g) (γ₀ : S₀ ≃ₜ L.carrier) (hγ₀ : ∀ q, γ₀ q = s (σ₀ q))
    (vec₀ : BundleClass G S₀ → (one ⟶ (hoCat.map Z ⋙ Λ).obj x₀))
    (P : x₀ ≅ hoCat.mk (surfaceObj m hm))
    (hP : ∀ K, vec₀ K ≫ (hoCat.map Z ⋙ Λ).map P.hom =
      surfaceVector hΦ Z h.hasUnitFaces_planar rfl
        (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) (asIso (shiftHom hΦ h hm))
        Λ v W₀ hW₀ (fun y => exists_chart_fin (S := L.carrier) y) h.1.2.1 h.2.1.2
        (classPullback (γ₀.symm : C(L.carrier, S₀)) K))
    (i₀ : Fin g) (hi : |-halfWidth g| ≤ radius g)
    (hkill : ∀ (last : Fin g), (last : ℕ) + 1 = g → ∀ {lam : Fin g → ℝ}
      {c : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins (Equiv.swap i₀ last) lam c η}
      (T : LevelChains φ φ' hΦ M) (σ : (T.S (levelPlace g g)).carrier ≃ₜ carrier g),
      T.ε ≤ halfWidth g / 2 → (∀ q, (σ q : EuclideanSpace ℝ (Fin 3)) = T.Ψ _ q) →
      ∀ f : C(carrier g, B),
        ¬((Handles.meridian i₀ hi).map f.continuous).Homotopic (Path.refl _) →
        T.vec Z Λ v W₀ hW₀ (levelPlace g g) (classPullback
              (σ : C((T.S (levelPlace g g)).carrier, carrier g)) (classPullback f ⟦W₀⟧)) ≫
            (hoCat.map Z ⋙ Λ).map
              ((T.sh' (levelPlace g g)).symm ≪≫ T.sh (levelPlace g g)).inv ≫
            (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g (Nat.sub_le g 1))) = 0)
    (f : C(carrier g, B))
    (hf : ¬((Handles.meridian i₀ hi).map f.continuous).Homotopic (Path.refl _)) :
    ∃ (b : k) (Y : C) (w : (hoCat.map Z ⋙ Λ).obj x₀ ⟶ Y) (w' : Y ⟶ one),
      (hoCat.map Z ⋙ Λ).map P.hom ≫ (hoCat.map Z ⋙ Λ).map bW ≫ (i (seamUnit E' 2)).hom =
          b • (w ≫ w') ∧
        vec₀ (classPullback (σ₀ : C(S₀, carrier g)) (classPullback f ⟦W₀⟧)) ≫ w = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i₀.pos; omega⟩
  obtain ⟨lam, c, η, M⟩ := Handles.Tower.exists_margins (Equiv.swap i₀ (Fin.last n))
  obtain ⟨q₀⟩ := hφ'.2.1.1
  choose ρ hρ hTop using exists_topLevel hφ hφ' hframe Z Λ v hv W₀ hW₀ (i (seamUnit E' 0)) h hm
    lower hlower hbW M hΦ₁ hΦi hΦd hΦo hΦr hΦend (ContinuousMap.const _ (φ' q₀))
    fun _ => ⟨PositiveFrame.ofPoint q₀, fun _ => rfl⟩
  obtain ⟨T, hTF, hTε⟩ := M.exists_levelChains hφ hφ' hΦ hframe (ContinuousMap.const _ (φ' q₀))
    (fun _ => ⟨PositiveFrame.ofPoint q₀, fun _ => rfl⟩)
    (lt_min hρ (half_pos (half_pos (radius_pos i₀))))
  obtain ⟨σ, γ, P₁, hσ, hγ, hP₁, -, ⟨α, hα, hup⟩, -⟩ := hTop T hTF (hTε.trans (min_le_left _ _))
  obtain ⟨d, hd⟩ := T.exists_y_last
  have hγσ : ∀ q, γ q = s (σ q) := fun q =>
    (Prod.ext_iff.1 (W.injective_outCollar (hΦi ((hγ q).trans
      ((hσ q).symm.trans (hs (σ q)).symm))))).2
  refine exists_killingFactor_of_meridian (hoCat.map Z ⋙ Λ) hend W₀ i₀ hi (i (seamUnit E' 2)) bW
    s _ σ₀ γ₀ hγ₀ vec₀ P hP σ γ (Or.inl hγσ) _ P₁ hP₁
    ((T.sh' (levelPlace (n + 1) (n + 1))).symm ≪≫ T.sh (levelPlace (n + 1) (n + 1)))
    ((hoCat.map Z ⋙ Λ).mapIso (eqToIso (congrArg hoCat.mk hd)) ≪≫ i d)
    (T.a' _ _ (rev_levelIndex_le (n + 1) (Nat.sub_le (n + 1) 1))) (T.a' _ _ (Fin.le_last _))
    ⟨α, hα, ?_⟩ (hkill (Fin.last n) rfl T σ (hTε.trans (min_le_right _ _)) hσ) f hf
  exact hup.trans (congrArg (· ≫ α) (T.a'_comp _ _ _ _ _).symm)

/-- **The clause of the handlebodies.** See the module's doc. -/
theorem exists_handleVectors_of_seam
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (Z : closedCells 2 (n := 1) (oriented E') ⟶ D) (Λ : hoCat D ⥤ C)
    (hend : ∀ f : one ⟶ one, ∃ c : k, f = c • 𝟙 one)
    (i : ∀ d, (hoCat.map Z ⋙ Λ).obj (hoCat.mk (unitObject (oriented E') d)) ≅ one)
    (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
    (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    {b₀ : B} (e₀ : W₀.proj ⁻¹' {b₀}) (ℓ : G → Path b₀ b₀)
    (hℓ : ∀ g, W₀.holonomy e₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ g))) = g)
    -- the surfaces at the middles of seams and the cells of bordisms
    {r : ClosedOrientedManifold 2 → ℕ}
    {eL : ∀ L : ClosedOrientedManifold 2, C(L.carrier, (Fin (r L) → ℝ) × (Fin 2 → ℝ))}
    {p : ClosedOrientedManifold 2 →
      (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {gL : ∀ L : ClosedOrientedManifold 2, L.carrier → X'}
    {AL : ∀ (L : ClosedOrientedManifold 2) y,
      ((Fin (r L) → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (gL L y)}
    {m : ClosedOrientedManifold 2 → (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {τ : ClosedOrientedManifold 2 → (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (h : ∀ L, IsPlanarSeam Φ φ φ' L.orientation (eL L) (p L) (gL L) (AL L) (m L) (τ L))
    (hm : ∀ L, closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) (m L))
    (lower : ∀ L, (ClosedOrientedManifold.empty 2 ⟶ L) →
      (hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶
        hoCat.mk (surfaceObj (m L) (hm L))))
    (hlower : ∀ L f, IsLowerCell (x := surfaceObj (m L) (hm L)) φ' (eL L) (gL L) (AL L) f
      (lower L f))
    (upper : ∀ L, (L ⟶ ClosedOrientedManifold.empty 2) →
      (hoCat.mk (surfaceObj (m L) (hm L)) ⟶
        hoCat.mk (unitObject (oriented E') (seamUnit E' 2))))
    (hupper : ∀ L f, IsUpperCell (x := surfaceObj (m L) (hm L)) φ' (eL L) (gL L) (AL L) f
      (upper L f))
    -- the handlebody
    {g : ℕ} {M : ClosedOrientedManifold 3} {H : Set M.carrier} {L : ClosedOrientedManifold 2}
    {W : BordismB (ClosedOrientedManifold.empty 2) L} {j : W.carrier → M.toBordism.carrier}
    (hH : IsSmoothHandlebody g H)
    (hj : IsOutgoingRegion (Manifold.OverHalfSpace.orientation 3 M.orientation) H W j)
    -- the lowest level is a sphere, the steps and the killed meridians
    (hsphere : ∀ {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
      {M : SlabMargins (Equiv.refl (Fin g)) lam c η} (T : LevelChains φ φ' hΦ M),
      Nonempty ((hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.x (levelIndex g 0))) ≅ one) ∧
        ∀ K, T.vec Z Λ v W₀ hW₀ (levelPlace g 0) K ≠ 0)
    (hustep : ∀ {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
      {M : SlabMargins (Equiv.refl (Fin g)) lam c η} (T : LevelChains φ φ' hΦ M)
      (_ : T.ε ≤ halfWidth g / 2)
      (ha : 0 < halfWidth g / 2) (har : halfWidth g / 2 < radius g), ∀ j < g, ∃ c : k, ∀ z,
        levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har j z ≫
            (hoCat.map Z ⋙ Λ).map (T.a _ _ (levelIndex_mono g j.le_succ)) =
          c • ∑ t, levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har (j + 1)
            (Fin.snoc z t))
    (hwstep : ∀ {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
      {M : SlabMargins (Equiv.refl (Fin g)) lam c η} (T : LevelChains φ φ' hΦ M)
      (_ : T.ε ≤ halfWidth g / 2)
      (ha : 0 < halfWidth g / 2) (har : halfWidth g / 2 < radius g), ∀ j < g,
        (∀ z, levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har j z = 0) ∨
        ∃ c : k, ∀ z,
          levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har (j + 1) z ≫
              (hoCat.map Z ⋙ Λ).map
                ((T.sh' (levelPlace g (j + 1))).symm ≪≫ T.sh (levelPlace g (j + 1))).inv ≫
              (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g j.le_succ)) ≫
              (hoCat.map Z ⋙ Λ).map ((T.sh' (levelPlace g j)).symm ≪≫ T.sh (levelPlace g j)).hom =
            c • levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har j (Fin.init z))
    (hkill : ∀ (i₀ last : Fin g), (last : ℕ) + 1 = g → ∀ {lam : Fin g → ℝ}
      {c : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins (Equiv.swap i₀ last) lam c η}
      (T : LevelChains φ φ' hΦ M) (σ₀ : (T.S (levelPlace g g)).carrier ≃ₜ carrier g),
      T.ε ≤ halfWidth g / 2 → (∀ q, (σ₀ q : EuclideanSpace ℝ (Fin 3)) = T.Ψ _ q) →
      ∀ (hi : |-halfWidth g| ≤ radius g) (f : C(carrier g, B)),
        ¬((Handles.meridian i₀ hi).map f.continuous).Homotopic (Path.refl _) →
        T.vec Z Λ v W₀ hW₀ (levelPlace g g) (classPullback
              (σ₀ : C((T.S (levelPlace g g)).carrier, carrier g)) (classPullback f ⟦W₀⟧)) ≫
            (hoCat.map Z ⋙ Λ).map
              ((T.sh' (levelPlace g g)).symm ≪≫ T.sh (levelPlace g g)).inv ≫
            (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g (Nat.sub_le g 1))) = 0) :
    ∃ (b : BundleClass G L.carrier →
        (one ⟶ (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj (m L) (hm L))))) (c d : k),
      (i (seamUnit E' 0)).inv ≫ (hoCat.map Z ⋙ Λ).map (lower L (Hom.mk W)) =
        c • ∑ᶠ Q ∈ extendingClasses W, (classMass Q : k) • b Q ∧
      (∀ Q, b Q ≫ (hoCat.map Z ⋙ Λ).map (upper L (Hom.mk W.reverse)) ≫
          (i (seamUnit E' 2)).hom =
        Set.indicator (extendingClasses W) (fun _ => d) Q • 𝟙 one) ∧
      ∀ (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hψ : L.orientation.Preserves L.orientation ψ),
        ∃ T : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj (m L) (hm L))) ⟶
            (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj (m L) (hm L))),
          (∀ Q, b Q ≫ T = b (classPullback (ContinuousMap.mk ψ.symm ψ.symm.continuous) Q)) ∧
          (i (seamUnit E' 0)).inv ≫ (hoCat.map Z ⋙ Λ).map
              (lower L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
                (ClosedOrientedManifold.isoOfDiffeo ψ hψ).hom)) =
            ((i (seamUnit E' 0)).inv ≫ (hoCat.map Z ⋙ Λ).map (lower L (Hom.mk W))) ≫ T := by
  -- the margins of the standard order and the bordism in space
  obtain ⟨lam, c, η, M₁⟩ := Handles.Tower.exists_margins (Equiv.refl (Fin g))
  have hlam : ∀ a, 0 ≤ lam a := fun a => (M₁.lam_pos a).le
  choose Φ₁ e s hΦ₁ hΦi hΦd hΦo hΦr hΦend hΦe hse using
    Handles.Tower.exists_levelImmersion hlam M₁.fderiv_ne_zero hH hj
  have hΦr' : range Φ₁ = smoothHandlebody g :=
    hΦr.trans (Set.ext fun q => Handles.Tower.height_le_zero_iff hlam q)
  have hΦend' : ∀ y, Φ₁ (W.outEnd y) ∈ carrier g := fun y =>
    (Handles.height_eq_zero_iff hlam _).1 (hΦend y)
  have hs : ∀ q, W.outEnd (s q) = e (Handles.carrierIncl g q) := hse
  have hsΦ : ∀ q : carrier g, Φ₁ (W.outEnd (s q)) = q := fun q =>
    (congrArg Φ₁ (hse q)).trans (hΦe _)
  -- the chains and their top level
  obtain ⟨q₀⟩ := hφ'.2.1.1
  choose ρ hρ hTop using exists_topLevel hφ hφ' hframe Z Λ v hv W₀ hW₀ (i (seamUnit E' 0)) (h L)
    (hm L) (lower L) (hlower L) (hupper L (Hom.mk W.reverse)) M₁ hΦ₁ hΦi hΦd hΦo hΦr' hΦend'
    (ContinuousMap.const _ (φ' q₀)) fun _ => ⟨PositiveFrame.ofPoint q₀, fun _ => rfl⟩
  have hρ' : 0 < if 0 < g then min ρ (halfWidth g / 2) else ρ := by
    split_ifs with hg
    exacts [lt_min hρ (half_pos (half_pos (radius_pos (⟨0, hg⟩ : Fin g)))), hρ]
  choose T hTF hTε using M₁.exists_levelChains hφ hφ' hΦ hframe (ContinuousMap.const _ (φ' q₀))
    (fun _ => ⟨PositiveFrame.ofPoint q₀, fun _ => rfl⟩) hρ'
  have hTρ : T.ε ≤ ρ := hTε.trans (by split_ifs; exacts [min_le_left _ _, le_rfl])
  choose σ₀ γ P hσ hγ hP hlow hup hT using hTop T hTF hTρ
  have hγσ : ∀ q, γ q = s (σ₀ q) := fun q =>
    (Prod.ext_iff.1 (W.injective_outCollar (hΦi ((hγ q).trans
      ((hσ q).symm.trans (hsΦ (σ₀ q)).symm))))).2
  obtain ⟨⟨iS⟩, hne⟩ := hsphere T
  obtain rfl | hg := Nat.eq_zero_or_pos g
  · -- genus zero: the sphere and its vector
    refine exists_handleVectors_zero
      (fun L => (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj (m L) (hm L))))
      (fun L f => (i (seamUnit E' 0)).inv ≫ (hoCat.map Z ⋙ Λ).map (lower L f))
      (fun L f => (hoCat.map Z ⋙ Λ).map (upper L f) ≫ (i (seamUnit E' 2)).hom) W e s hs hend
      (((hoCat.map Z ⋙ Λ).mapIso P).symm ≪≫ iS) _ ?_ (hT (Hom.mk W))
    have K : BundleClass G (T.S (levelPlace 0 0)).carrier :=
      classPullback (ContinuousMap.const _ b₀) ⟦W₀⟧
    exact ⟨_, fun h0 => hne K (Eq.trans ((Iso.comp_inv_eq
      ((hoCat.map Z ⋙ Λ).mapIso P)).2 ((hP K).trans h0).symm).symm Limits.zero_comp)⟩
  have hrad : 0 < radius g := radius_pos (⟨0, hg⟩ : Fin g)
  have hhw : |-halfWidth g| ≤ radius g := by
    rw [abs_neg, halfWidth, abs_of_pos (half_pos hrad)]
    exact (half_lt_self hrad).le
  have ha : 0 < halfWidth g / 2 := half_pos (half_pos hrad)
  have har : halfWidth g / 2 < radius g :=
    (half_lt_self (half_pos hrad)).trans (half_lt_self hrad)
  have hTw : T.ε ≤ halfWidth g / 2 := (if_pos hg ▸ hTε).trans (min_le_right _ _)
  obtain ⟨d₀, hd₀⟩ := T.exists_x_zero
  obtain ⟨d₁, hd₁⟩ := T.exists_y_last
  refine exists_handleVectors_of_levels (one := one) hend (hoCat.map Z ⋙ Λ)
    (zObj := fun L => hoCat.mk (surfaceObj (m L) (hm L))) (i (seamUnit E' 0)) (i (seamUnit E' 2))
    lower upper W e s hs W₀ hW₀ e₀ ℓ hℓ ha har
    (fun _ => -halfWidth g) (fun _ => hhw) (fun i => hoCat.mk (T.x i)) T.a T.a_comp
    (fun i => hoCat.mk (T.y i)) T.a' T.a'_comp
    ((hoCat.map Z ⋙ Λ).mapIso (eqToIso (congrArg hoCat.mk hd₀)) ≪≫ i d₀)
    ((hoCat.map Z ⋙ Λ).mapIso (eqToIso (congrArg hoCat.mk hd₁)) ≪≫ i d₁)
    (S := fun l => (T.S l).carrier) T.inHandlebody σ₀ (fun q => Subtype.ext (hσ q).symm)
    (T.vec Z Λ v W₀ hW₀) (fun l => (T.sh' l).symm ≪≫ T.sh l) iS (hne _)
    (hustep T hTw ha har) (hwstep T hTw ha har) P _ γ hγσ hP hlow hup
    (fun f i₀ hf => exists_meridianFactor hφ hφ' hΦ hframe Z Λ hend i v hv W₀ hW₀ (h L) (hm L)
      (lower L) (hlower L) (hupper L (Hom.mk W.reverse)) hΦ₁ hΦi hΦd hΦo hΦr' hΦend' hsΦ σ₀ γ
      hγσ (T.vec Z Λ v W₀ hW₀ (levelPlace g g)) P hP i₀ hhw
      (fun last hlast _ _ _ _ T' σ hε hσ => hkill i₀ last hlast T' σ hε hσ hhw) f hf)
    (hT (Hom.mk W))

end FusionFieldTheory
