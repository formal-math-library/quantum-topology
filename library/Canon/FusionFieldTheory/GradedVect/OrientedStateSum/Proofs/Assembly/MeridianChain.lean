/-
The tower which cuts one meridian at the first step of its reversed chain.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.LongSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.MeridianEnds
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.GenusPositive
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.TopSlab
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.TopVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Chain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.EndLevel
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelImmersion
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Margins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Reversed
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SeamChain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StandardLevels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.UpperChain
import Canon.Lemmas.FusionFieldTheory.Closed.HandlebodyLoops

/-!
# The tower of a meridian

For each hole there is a tower whose last step holds all the critical points of its band in the
slab of that hole.  Its reversed chain begins at the standard surface and ends at a unit, and the
long side is, through the motion of the standard surface to the end of the bordism, the upper
cell of the reversed bordism.  So if the first step of that chain kills the vectors of the
colours that move the meridian of the hole, the covector of the bordism factors through maps
that kill these vectors at any other tower.

## Main results

* `FusionFieldTheory.exists_reversedShiftedChain`: the reversed chain from a top surface.
* `FusionFieldTheory.exists_meridianTower`: **the tower of a meridian.**
-/

open CategoryTheory Module Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
  Topology Set
open Surface.StandardModel (centre radius)
open FusionFieldTheory.Handles.Tower (height halfWidth planeCoords spaceCoords_planeCoords reflectZ)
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

set_option maxHeartbeats 800000 in
omit [Fintype G] [CharZero k] in
/-- **The reversed chain from a top surface.** The reversed chain of a tower with one small radius
begins at an object to which any surface that is the top level is shifted, and ends at a unit. -/
theorem exists_reversedShiftedChain
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    {g : ℕ} {lam : Fin g → ℝ} (hlam : ∀ j, 0 ≤ lam j) {c : Fin (g + 1) → ℝ}
    (hlast : c (Fin.last g) = 0) {η ε : ℝ}
    (hregη : ∀ l q, height g lam q ≤ η → |height g lam q - c l| ≤ η →
      fderiv ℝ (height g lam) q ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2)
    {ts : Fin (g + 2) → ℝ} (hts : Monotone ts) (hε : 0 < ε) (hεη : ε ≤ η) (hε1 : ε ≤ 1)
    (hsucc : ∀ l, ts l.succ = c l)
    (hlow : ∀ q, height g lam q ≤ c (Fin.last g) + η → ts 0 + ε < height g lam q)
    (F₀ : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E'))
    (hF₀ : ∀ z, ∃ y : PositiveFrame φ', ∀ a,
      (⟨(F₀ z).proj, (F₀ z).basis a⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        ⟨y.proj, y.vec a⟩)
    {S : ClosedOrientedManifold 2} {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨd : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ z))
    (hΨr : range Ψ = {q | height g lam q = ts (Fin.last g).succ})
    (hor : ∀ z (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) z)),
      b.orientation = S.orientation.toFun z → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ z (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ z (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        gradient (height g lam) (Ψ z)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    {q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hq : IsSurface φ' q S.orientation fun z => planeCoords (Ψ z)) :
    ∃ (t : (((oriented E').obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌)
      (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
        ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t)
      (y : Fin (g + 2) → (closedCells 2 (n := 1) (oriented E')).Obj)
      (a : ∀ i j, i ≤ j → (hoCat.mk (y i) ⟶ hoCat.mk (y j)))
      (sh : hoCat.mk (surfaceObj q hq.hasUnitFaces) ≅ hoCat.mk (y 0)),
      t.1.1 = Handles.Tower.chainIntervals (fun j => -ts j.rev)
        (Handles.Tower.monotone_neg_rev hts) hε ∧
      t.1.2 0 = heightGraph (fun q => -height g lam q)
        (F₀.comp (⟨Subtype.val, continuous_subtype_val⟩ :
          C({q : EuclideanSpace ℝ (Fin 3) // -ts (Fin.rev 0) - ε < -height g lam q ∧
            -height g lam q < -ts (Fin.rev (Fin.last (g + 1))) + ε}, EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ i j (hij : i ≤ j), ∃ hs ht', a i j hij = loopedHom
        (Handles.Tower.chainFace (SimplexCategory.mkOfLe i j hij) t) (ht.map_loopIndexMap _)
        hs ht') ∧
      (∀ i j l (hij : i ≤ j) (hjl : j ≤ l), a i j hij ≫ a j l hjl = a i l (hij.trans hjl)) ∧
      (∃ d, y (Fin.last (g + 1)) = unitObject (oriented E') d) ∧
      Handles.Tower.IsLevelShift φ' S.orientation (fun q => -height g lam q) 0 ε
        (reflectZ ∘ Ψ) (fun z => planeCoords (Ψ z)) sh := by
  -- the chains
  obtain ⟨t, htI, ht, htG⟩ := Handles.Tower.exists_chainCell hlam hlast hregη hregion hts hε
    hεη hε1 hsucc hlow (F₀.comp ⟨Subtype.val, continuous_subtype_val⟩)
  obtain ⟨t', htI', ht', htG'⟩ := Handles.Tower.exists_reversedChainCell hlam hlast hregη hregion
    hts hε hεη hε1 hsucc hlow
    (F₀.comp ⟨Subtype.val, continuous_subtype_val⟩)
  obtain ⟨x, -, hx, -, -⟩ := Handles.Tower.exists_chainHoms t ht
  obtain ⟨y, a', hy, ha', hcomp'⟩ := Handles.Tower.exists_chainHoms t' ht'
  have htop : ts (Fin.last g).succ = 0 := by rw [hsucc, hlast]
  have hlast' : ts (Fin.last (g + 1)) = 0 := by rw [← Fin.succ_last, hsucc, hlast]
  obtain ⟨d₁, hd₁⟩ := Handles.Tower.exists_unitObject_of_empty t' ht' (Fin.last (g + 1))
    (eq_empty_iff_forall_notMem.2 fun z hz => by
      obtain ⟨hzt, hbox⟩ := hz
      rw [htG'] at hzt
      obtain ⟨q, w, rfl⟩ := hzt
      have hb := (hbox 2).1
      rw [htI'] at hb
      replace hb : -ts (Fin.last (g + 1)).rev - ε < -height g lam q.1 := hb
      have e0 : ts (Fin.last (g + 1)).rev = ts 0 := congrArg ts (Fin.rev_last _)
      refine (hlow q.1 (by linarith [hts (Fin.zero_le (Fin.last (g + 1)))])).not_gt ?_
      linarith)
  have hy₁ : y (Fin.last (g + 1)) = unitObject (oriented E') d₁ :=
    HigherBord.objZero_injective _ ((hy _).symm.trans hd₁)
  obtain ⟨-, sh', -, hshift'⟩ := Handles.Tower.exists_standardShifts hφ' hlam hlast hregη hregion
    hts hε hεη hε1 hsucc F₀ hF₀ htI htG ht htI' htG' ht' hx hy
    (Fin.last g) hΨ hΨi hΨd hΨr hor hq fun _ => rfl
  rw [Fin.rev_rev, htop, neg_zero] at hshift'
  have hrev : (Fin.last g).succ.rev = 0 := by rw [Fin.succ_last, Fin.rev_last]
  revert sh'
  rw [hrev]
  intro sh' hshift'
  exact ⟨t', ht', y, a', sh', htI', htG', ha', hcomp', ⟨d₁, hy₁⟩, hshift'⟩

set_option maxHeartbeats 800000 in
omit [Fintype G] [CharZero k] in
/-- **The tower of a meridian.** See the module's doc. -/
theorem exists_meridianTower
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
    -- the surface at the middle of a seam and its cells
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
    (hΦr : range Φ₁ = smoothHandlebody g)
    (hΦend : ∀ y, Φ₁ (W.outEnd y) ∈ Surface.StandardModel.carrier g)
    {s : Surface.StandardModel.carrier g ≃ₜ L.carrier}
    (hs : ∀ q : Surface.StandardModel.carrier g, Φ₁ (W.outEnd (s q)) = q)
    -- the vectors of another tower
    {S₀ : Type} [TopologicalSpace S₀] {x₀ : hoCat (closedCells 2 (n := 1) (oriented E'))}
    (σ₀ : S₀ ≃ₜ Surface.StandardModel.carrier g) (γ₀ : S₀ ≃ₜ L.carrier)
    (hγ₀ : ∀ q, γ₀ q = s (σ₀ q))
    (vec₀ : BundleClass G S₀ → (one ⟶ (hoCat.map Z ⋙ Λ).obj x₀))
    (P : x₀ ≅ hoCat.mk (surfaceObj m hm))
    (hP : ∀ Q, vec₀ Q ≫ (hoCat.map Z ⋙ Λ).map P.hom =
      surfaceVector hΦ Z h.hasUnitFaces_planar rfl
        (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) (asIso (shiftHom hΦ h hm))
        Λ v W₀ hW₀ (fun y => exists_chart_fin (S := L.carrier) y) h.1.2.1 h.2.1.2
        (classPullback (γ₀.symm : C(L.carrier, S₀)) Q))
    (i₀ : Fin g) {ρ₀ : ℝ} (hρ₀ : |ρ₀| ≤ radius g) :
    ∃ (lam : Fin g → ℝ) (c : Fin (g + 1) → ℝ) (η : ℝ) (ts : Fin (g + 2) → ℝ) (ε : ℝ)
      (hts : Monotone ts) (hε : 0 < ε)
      (F₀ : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E'))
      (t : (((oriented E').obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌)
      (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
        ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t)
      (y : Fin (g + 2) → (closedCells 2 (n := 1) (oriented E')).Obj)
      (a : ∀ i j, i ≤ j → (hoCat.mk (y i) ⟶ hoCat.mk (y j)))
      (k₀ : Fin g) (S : ClosedOrientedManifold 2) (Ψ : S.carrier → EuclideanSpace ℝ (Fin 3))
      (σ : S.carrier ≃ₜ Surface.StandardModel.carrier g)
      (p₁ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
      (hp₁ : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p₁)
      (q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
      (hpq : (stabiliseLevel hΦ).app (op ⦋0⦌) p₁ = q)
      (hq : IsSurface φ' q S.orientation fun z => planeCoords (Ψ z))
      (eS : C(S.carrier, (Fin 1 → ℝ) × (Fin 2 → ℝ))) (heS : Function.Injective eS)
      (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p₁.1.2 0) =
        range (surfacePoints eS))
      (sh : hoCat.mk (surfaceObj q hq.hasUnitFaces) ≅ hoCat.mk (y 0)),
      (∀ j, 0 < lam j) ∧ Monotone c ∧ c (Fin.last g) = 0 ∧
      (∀ l q, height g lam q ≤ η → |height g lam q - c l| ≤ η →
        fderiv ℝ (height g lam) q ≠ 0) ∧
      (∀ (j : Fin g) (q : EuclideanSpace ℝ (Fin 3)),
        |(|q 0 - centre g j|) - halfWidth g| ≤ η →
        height g lam q ∈ Icc (c 0 - η) η →
        fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
          fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0) ∧
      (∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), height g lam q ∈ Icc (c k₀.castSucc - η) (c k₀.succ + η) →
        halfWidth g - η ≤ |q 0 - centre g i₀| →
        fderiv ℝ (height g lam) q ≠ 0) ∧
      ε ≤ η ∧ ε ≤ 1 ∧ (∀ l, ts l.succ = c l) ∧ (k₀ : ℕ) + 1 = g ∧
      t.1.1 = Handles.Tower.chainIntervals (fun j => -ts j.rev)
        (Handles.Tower.monotone_neg_rev hts) hε ∧
      t.1.2 0 = heightGraph (fun q => -height g lam q)
        (F₀.comp (⟨Subtype.val, continuous_subtype_val⟩ :
          C({q : EuclideanSpace ℝ (Fin 3) // -ts (Fin.rev 0) - ε < -height g lam q ∧
            -height g lam q < -ts (Fin.rev (Fin.last (g + 1))) + ε}, EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ i j (hij : i ≤ j), ∃ hs ht', a i j hij = loopedHom
        (Handles.Tower.chainFace (SimplexCategory.mkOfLe i j hij) t) (ht.map_loopIndexMap _)
        hs ht') ∧
      (∀ z, eS z = planeCoords (Ψ z)) ∧ (∀ z, (σ z : EuclideanSpace ℝ (Fin 3)) = Ψ z) ∧
      Handles.Tower.IsLevelShift φ' S.orientation (fun q => -height g lam q) 0 ε
        (reflectZ ∘ Ψ) (fun z => planeCoords (Ψ z)) sh ∧
      ((∀ f : C(Surface.StandardModel.carrier g, B),
          ¬((Handles.meridian i₀ hρ₀).map f.continuous).Homotopic (Path.refl _) →
          surfaceVector hΦ Z hp₁ hpq hq.hasUnitFaces sh (e := eS) Λ v W₀ hW₀
              (fun y => exists_chart_fin (S := S.carrier) y) heS hsupp
              (classPullback (σ : C(S.carrier, Surface.StandardModel.carrier g))
                (classPullback f ⟦W₀⟧)) ≫
            (hoCat.map Z ⋙ Λ).map (a 0 1 (Fin.zero_le _)) = 0) →
        ∀ f : C(Surface.StandardModel.carrier g, B),
          ¬((Handles.meridian i₀ hρ₀).map f.continuous).Homotopic (Path.refl _) →
          ∃ (b : k) (Y : C) (w : (hoCat.map Z ⋙ Λ).obj x₀ ⟶ Y) (w' : Y ⟶ one),
            (hoCat.map Z ⋙ Λ).map P.hom ≫ (hoCat.map Z ⋙ Λ).map bW ≫
                (i (seamUnit E' 2)).hom = b • (w ≫ w') ∧
              vec₀ (classPullback (σ₀ : C(S₀, Surface.StandardModel.carrier g))
                (classPullback f ⟦W₀⟧)) ≫ w = 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i₀.pos; omega⟩
  -- the tower that cuts the hole first
  obtain ⟨lam, c, η, hlam, hc, hlast, hη, hregη, hslice, -, hregion, hout⟩ :=
    Handles.Tower.exists_slabTower i₀ (Fin.last n)
  have hlam' : ∀ j, 0 ≤ lam j := fun j => (hlam j).le
  obtain ⟨ts, r₀, hts, hr₀, hrη₀, hr1₀, hsucc, hgap₀, hlow₀⟩ :=
    Handles.Tower.exists_levelRadius hlam' hc hη
  obtain ⟨q₀⟩ := hφ'.2.1.1
  let F₀ : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E') := ContinuousMap.const _ (φ' q₀)
  have hF₀ : ∀ z, ∃ y : PositiveFrame φ', ∀ a,
      (⟨(F₀ z).proj, (F₀ z).basis a⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        ⟨y.proj, y.vec a⟩ := fun _ => ⟨PositiveFrame.ofPoint q₀, fun _ => rfl⟩
  have hreg₀ : ∀ q, height (n + 1) lam q = 0 → fderiv ℝ (height (n + 1) lam) q ≠ 0 := fun q hq =>
    hregη (Fin.last _) q (hq.le.trans hη.le) (by rw [hq, hlast]; simpa using hη.le)
  have hT := Handles.Tower.contDiff_height (g := n + 1) hlam'
  have hΦr' : range Φ₁ = {q | height (n + 1) lam q ≤ 0} := hΦr.trans
    (Set.ext fun q => (Handles.Tower.height_le_zero_iff hlam' q).symm)
  have hΦend' : ∀ y, height (n + 1) lam (Φ₁ (W.outEnd y)) = 0 := fun y =>
    (Handles.height_eq_zero_iff hlam' _).2 (hΦend y)
  have htop : ts (Fin.last (n + 1)).succ = 0 := by rw [hsucc, hlast]
  -- the standard surface and its motion to the end
  obtain ⟨S, Ψ, hΨ, hΨi, hΨd, hΨr, hor, -, hbox⟩ := Handles.Tower.exists_standardLevel hlam' hlast
    hregη hregion hts hr₀ hrη₀ hr1₀ hsucc (Fin.last (n + 1))
  have hinjP : Function.Injective planeCoords :=
    Function.LeftInverse.injective spaceCoords_planeCoords
  have hdS : ∀ z, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
      (fun z => planeCoords (Ψ z)) z) := fun z => by
    rw [show (fun z => planeCoords (Ψ z)) = planeCoords ∘ Ψ from rfl,
      mfderiv_comp z planeCoords.mdifferentiableAt (hΨ.mdifferentiable (by simp) z),
      planeCoords.mfderiv_eq]
    exact hinjP.comp (hΨd z)
  obtain ⟨p₁, q, hp₁, hpq, hq, -, hI, hsupp, γA, AA, hγA, hAA, hposA, hmemA⟩ :=
    Handles.Tower.exists_planarSurface hφ hΦ hframe S.orientation
      (e := fun z => planeCoords (Ψ z)) (planeCoords.contMDiff.comp hΨ) (hinjP.comp hΨi) hdS
      _ fun z => hbox z _ rfl
  obtain ⟨f, hf, hfΨ⟩ := Handles.Tower.exists_endLevelDiffeo hT hreg₀ hΦ₁ hΦi hΦd hΦo hΦr' hΦend'
    hΨ hΨi hΨd (by rw [hΨr, htop]) hor
  have hcar : ∀ z, Ψ z ∈ Surface.StandardModel.carrier (n + 1) := fun z =>
    (Handles.height_eq_zero_iff hlam' _).1 ((hΨr.le (mem_range_self z)).trans htop)
  have hbij : Function.Bijective fun z => (⟨Ψ z, hcar z⟩ : Surface.StandardModel.carrier (n + 1)) :=
    ⟨fun a b h => hΨi (congrArg Subtype.val h), fun q => by
      obtain ⟨z, hz⟩ := hΨr.ge
        (show height (n + 1) lam q.1 = ts (Fin.last (n + 1)).succ from
          ((Handles.height_eq_zero_iff hlam' _).2 q.2).trans htop.symm)
      exact ⟨z, Subtype.ext hz⟩⟩
  let σ : S.carrier ≃ₜ Surface.StandardModel.carrier (n + 1) :=
    (hΨ.continuous.subtype_mk hcar).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have hγ : ∀ z, f.symm z = s (σ z) := fun z => by
    have key : Φ₁ (W.outEnd (f.symm z)) = Φ₁ (W.outEnd (s (σ z))) := by
      rw [← hfΨ, f.apply_symm_apply, hs]
      rfl
    exact (Prod.ext_iff.1 (W.injective_outCollar (hΦi key))).2
  let eS : C(S.carrier, (Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
    ⟨fun z => planeCoords (Ψ z), planeCoords.continuous.comp hΨ.continuous⟩
  obtain ⟨P₁, σm, hσm, hσ₀, hσ₁, R, Hm, gH, AH, hP₁, hgr, -, hHs, hHi, hHb, -,
      hH0, hH1, hgH, hAH, hposH, hP₁v, -⟩ :=
    exists_topVectors hφ hφ' hΦ hframe Z Λ v hv W₀ hW₀
      (fun y => exists_chart_fin (S := S.carrier) y)
      (fun y => exists_chart_fin (S := L.carrier) y) (eS := eS) hp₁ hpq hq.hasUnitFaces
      (planeCoords.contMDiff.comp hΨ) (hinjP.comp hΨi) hdS hI hsupp hγA AA hAA hposA hmemA
      (Iso.refl _) h hm f.symm (preserves_symm f hf) (i (seamUnit E' 0)) lower hlower
  -- the long side from the standard surface
  obtain ⟨ρ, hρ, hlong⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ {m₁ : ℕ} {ts' : Fin (m₁ + 1) → ℝ} {r : ℝ}
      {hts' : Monotone ts'} (hr : 0 < r), r ≤ ρ → ts' 0 = 0 → r < ts' (Fin.last m₁) - r →
      (∀ z, height (n + 1) lam z ≤ η → r - ts' (Fin.last m₁) < height (n + 1) lam z) →
      ∀ {t : (((oriented E').obj (1 : ℕ)).obj
          (op (loopIndex 2 ((consFunctor 0).obj (⦋m₁⦌, zeroIndex 0))))) _⦋0⦌}
        (e₁ : C({z // ts' 0 - r < -height (n + 1) lam z ∧
          -height (n + 1) lam z < ts' (Fin.last m₁) + r}, OrthonormalFrameB 3 E')),
      t.1.1 = Handles.Tower.chainIntervals ts' hts' hr →
      t.1.2 0 = heightGraph (fun z => -height (n + 1) lam z) e₁ → (∀ z h, e₁ ⟨z, h⟩ = F₀ z) →
      ∀ (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
          ((consFunctor 0).obj (⦋m₁⦌, zeroIndex 0)) t)
        {x₁ y₁ : (closedCells 2 (n := 1) (oriented E')).Obj} {a₁ : hoCat.mk x₁ ⟶ hoCat.mk y₁},
      (∃ hs ht, a₁ = loopedHom
        (Handles.Tower.chainFace (SimplexCategory.mkOfLe 0 (Fin.last m₁) (Fin.zero_le _)) t)
        (h.map_loopIndexMap _) hs ht) →
      ∀ (sh : hoCat.mk (surfaceObj q hq.hasUnitFaces) ≅ hoCat.mk x₁),
      Handles.Tower.IsLevelShift φ' S.orientation (fun z => -height (n + 1) lam z) (ts' 0) r
        (reflectZ ∘ Ψ) (fun z => planeCoords (Ψ z)) sh →
      ∃ α, IsIso α ∧ sh.inv ≫ P₁.hom ≫ bW = a₁ ≫ α := by
    obtain ⟨ρ, hρ, hup⟩ := exists_shiftedPath_comp_upperCell hφ' hΦ hframe h hm hbW hT
      (Handles.Tower.height_reflectZ _ _) hη (Handles.Tower.isCompact_height_le hlam' η) hregion
      hreg₀ hΦ₁ hΦi hΦd hΦo hΦr' hΦend' F₀ hF₀
    refine ⟨ρ, hρ, fun {m₁ ts' r hts'} hr hrρ h0 hlen hbelow {t} e₁ htI htG he₁ ht {x₁ y₁ a₁} ha₁
      sh hsh => ?_⟩
    obtain ⟨α, hα, e⟩ := hup hr hrρ h0 hlen hbelow e₁ htI htG he₁ ht ha₁ hΨ hΨi hΨd
      (hΨr.trans (by rw [htop])) hor hp₁ hpq f.symm (preserves_symm f hf)
      (fun z => (hfΨ _).symm.trans (congrArg Ψ (f.apply_symm_apply z))) hsh hσm hσ₀ hσ₁ hgr hHs
      hHi hHb hH0 hH1 hgH hAH hposH
    exact ⟨α, hα, Eq.trans (by simp [shiftedPathHom, hP₁]) e⟩
  let ε := min r₀ ρ
  have hε : 0 < ε := lt_min hr₀ hρ
  have hεr : ε ≤ r₀ := min_le_left _ _
  have hlow : ∀ q, height (n + 1) lam q ≤ c (Fin.last _) + η →
      ts 0 + ε < height (n + 1) lam q := fun q hq => by linarith [hlow₀ q hq]
  -- the chains
  have hlast' : ts (Fin.last (n + 1 + 1)) = 0 := by rw [← Fin.succ_last, hsucc, hlast]
  obtain ⟨t', ht', y, a', sh', htI', htG', ha', hcomp', ⟨d₁, hy₁⟩, hshift'⟩ :=
    exists_reversedShiftedChain hφ' hlam' hlast hregη hregion hts hε (hεr.trans hrη₀)
      (hεr.trans hr1₀) hsucc hlow F₀ hF₀ hΨ hΨi hΨd hΨr hor hq
  have e0 : -ts (Fin.rev (0 : Fin (n + 1 + 2))) = 0 := by rw [Fin.rev_zero, hlast', neg_zero]
  obtain ⟨α, hα, heq⟩ := hlong hε (min_le_right _ _) e0
    (by
      rw [Fin.rev_last]
      linarith [hgap₀ (Fin.last _), hts (Fin.zero_le (Fin.last (n + 1)).castSucc),
        (congrArg ts (Fin.succ_last (n + 1))).trans hlast'])
    (fun z hz => by rw [Fin.rev_last]; linarith [hlow z (by rw [hlast]; linarith)])
    _ htI' htG' (fun _ _ => rfl) ht' (ha' 0 (Fin.last _) (Fin.zero_le _)) sh'
    (by rw [e0]; exact hshift')
  refine ⟨lam, c, η, ts, ε, hts, hε, F₀, t', ht', y, a', Fin.last n, S, Ψ, σ, p₁, hp₁, q, hpq,
    hq, eS, hinjP.comp hΨi, hsupp, sh', hlam, hc.monotone, hlast, hregη, hslice, hregion, hout,
    hεr.trans hrη₀, hεr.trans hr1₀, hsucc, by simp, htI', htG', ha', fun _ => rfl, fun _ => rfl,
    hshift', fun hkill f₀ hf₀ => ?_⟩
  let V := hoCat.map Z ⋙ Λ
  refine exists_killingFactor_of_meridian V hend W₀ i₀ hρ₀ (i (seamUnit E' 2)) bW s
    _ σ₀ γ₀ hγ₀ vec₀ P hP σ f.symm.toHomeomorph (Or.inl hγ)
    (surfaceVector hΦ Z hp₁ hpq hq.hasUnitFaces sh' (e := eS) Λ v W₀ hW₀
      (fun y => exists_chart_fin (S := S.carrier) y) (hinjP.comp hΨi)
      hsupp) (sh'.symm ≪≫ P₁) (fun Q => ?_)
    (Iso.refl _) (V.mapIso (eqToIso (congrArg hoCat.mk hy₁)) ≪≫ i d₁) (a' 0 1 (Fin.zero_le _))
    (a' 1 _ (Fin.le_last _)) ⟨α, hα, ?_⟩ (fun f' hf' => ?_) f₀ hf₀
  · refine Eq.trans ?_ (hP₁v Q)
    have key : ∀ {a : hoCat D} {b b' b'' : hoCat (closedCells 2 (n := 1) (oriented E'))}
        (e : a ≅ (hoCat.map Z).obj b) (s : b ≅ b') (g : b ⟶ b''),
        Λ.map (e ≪≫ (hoCat.map Z).mapIso s).hom ≫ Λ.map ((hoCat.map Z).map (s.inv ≫ g)) =
          Λ.map (e ≪≫ (hoCat.map Z).mapIso (Iso.refl b)).hom ≫ Λ.map ((hoCat.map Z).map g) :=
      fun e s g => by simp [← Functor.map_comp]
    simp only [surfaceVector, Category.assoc]
    exact whisker_eq _ (key _ sh' P₁.hom)
  · rw [hcomp', Iso.refl_hom, Category.id_comp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    exact heq
  · simpa [V] using hkill f' hf'

end FusionFieldTheory
