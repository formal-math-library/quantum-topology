/-
The maps to the space of a surface without points given by a cut of the cylinder.
-/
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.GilmerMasbaum.PointTests
import Canon.Lemmas.Bordism.GluingRegroup

/-!
# Maps of fillings through a cut

Let a bordism `Z` from `S` to itself be cut into `D` and `C` along a surface `T`, and let each
system of banded points on `S` come with combinations of tangles in `D`, in `C` and in `Z`.  A
filling glued with `D` is a linked bordism to `T`, and a test glued with `C` one from `T`; the
value of the two is that of the filling, the test and the three tangles in one manifold.  So when
in every such manifold the pairs of tangles in `D` and `C` sum to the tangles in `Z`, the systems
map to the space of `T` as `WRT.PointStateSpace.exists_bases_of_tests` asks.

## Main results

* `WRT.PointFilling.theta_cut_eq`
* `WRT.PointFilling.exists_cutMaps`
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT.PointFilling

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
  (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue p A W (θ W))
  {S T : ExtendedSurface} {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {Z : ExtendedBordismB S S} {i₁ : D.toBordismB.carrier → Z.toBordismB.carrier}
  {i₂ : C.toBordismB.carrier → Z.toBordismB.carrier}

include hp hA hθ

/-- The value of `θ` on a filling glued with `D` and a test glued with `C` is that of the filling,
`Z` and the test glued, with the same pieces of the link. -/
theorem theta_cut_eq (hDC : D.IsGluing C Z i₁ i₂) {E E' : ExtendedSurface}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] {W : ExtendedBordismB E S}
    {N : ExtendedBordismB S E'} {L : Set W.toBordismB.carrier} {T₁ : Set D.toBordismB.carrier}
    {T₂ : Set C.toBordismB.carrier} {K : Set N.toBordismB.carrier}
    {WZ : ExtendedBordismB E S} {j₁ : W.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : Z.toBordismB.carrier → WZ.toBordismB.carrier} (hWZ : W.IsGluing Z WZ j₁ j₂)
    {X : ExtendedBordismB E E'} {k₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {k₂ : N.toBordismB.carrier → X.toBordismB.carrier} (hX : WZ.IsGluing N X k₁ k₂)
    {WD : ExtendedBordismB E T} {e₁ : W.toBordismB.carrier → WD.toBordismB.carrier}
    {e₂ : D.toBordismB.carrier → WD.toBordismB.carrier} (hWD : W.IsGluing D WD e₁ e₂)
    {LD : Skein.FramedLink (𝓡∂ (2 + 1)) WD.toBordismB.carrier}
    (hLD : (LD : Set WD.toBordismB.carrier) = e₁ '' L ∪ e₂ '' T₁)
    {CN : ExtendedBordismB T E'} {l₁ : C.toBordismB.carrier → CN.toBordismB.carrier}
    {l₂ : N.toBordismB.carrier → CN.toBordismB.carrier} (hCN : C.IsGluing N CN l₁ l₂)
    {LC : Skein.FramedLink (𝓡∂ (2 + 1)) CN.toBordismB.carrier}
    (hLC : (LC : Set CN.toBordismB.carrier) = l₁ '' T₂ ∪ l₂ '' K) :
    ∃ LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
      (LX : Set X.toBordismB.carrier) =
        k₁ '' (j₁ '' L ∪ j₂ '' (i₁ '' T₁ ∪ i₂ '' T₂)) ∪ k₂ '' K ∧
      IsExtendedValue p A X LX
        (θ ((fillingLinked WD LD).comp (CN.toLinked LC).withEmptyTarget)) := by
  obtain ⟨X', LX', a₁, a₂, hX', hLX', hz⟩ :=
    (isGluedValue_iff hp hA hθ (M := WD) (L := LD) (N := CN) (K := LC)).2 rfl
  obtain ⟨hw, ψ, hψo, hψ₁, hψ₂, hψ₃, hψ₄⟩ := hDC.exists_regroup hWZ hX hWD hCN hX'
  obtain ⟨LX, hLX⟩ := Skein.OtherBridge.exists_framedLink_preimage ψ.symm.isLocalDiffeomorph
    ψ.symm.injective ((show range ψ.symm = univ from ψ.symm.surjective.range_eq) ▸ isClosed_univ)
    LX'
  have hset : (LX : Set X.toBordismB.carrier) = ψ '' (LX' : Set X'.toBordismB.carrier) :=
    hLX.trans (ψ.toEquiv.image_eq_preimage_symm _).symm
  refine ⟨LX, ?_, hz.of_diffeomorph ψ hψo hw hset⟩
  rw [hset, hLX', hLD, hLC]
  simp only [image_union, image_image, hψ₁, hψ₂, hψ₃, hψ₄]
  ac_rfl

open PointStateSpace in
/-- **The maps through a cut.**  Let the combinations `(c i, V i)` of tangles in `Z` keep the
vectors of the glued fillings, and let in every gluing of a filling of one system, `Z` and a test
of another the sum over the pairs of tangles in `D` and `C` be the sum over the tangles in `Z`,
times a nonzero factor, for one system, and zero for two.  Then the fillings map to the space of
`T` with functionals which recover the values against all tests. -/
theorem exists_cutMaps (hDC : D.IsGluing C Z i₁ i₂) {I : Type*} (P : I → BandedPoints S)
    {J J' J'' : I → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (J' i)] [∀ i, Fintype (J'' i)]
    (a : ∀ i, J i → ℂ) (TD : ∀ i, J i → Set D.toBordismB.carrier)
    (b : ∀ i, J' i → ℂ) (TC : ∀ i, J' i → Set C.toBordismB.carrier)
    (c : ∀ i, J'' i → ℂ) (V : ∀ i, J'' i → Set Z.toBordismB.carrier) (s : I → ℂ)
    (hs : ∀ i, s i ≠ 0)
    (hD : ∀ i l (F : PointFilling (P i)) (WD : ExtendedBordismB F.1.1 T) (e₁ e₂),
      F.2.1.IsGluing D WD e₁ e₂ → ∃ LD : Skein.FramedLink (𝓡∂ (2 + 1)) WD.toBordismB.carrier,
        (LD : Set WD.toBordismB.carrier) = e₁ '' F.2.2.1 ∪ e₂ '' TD i l)
    (hC : ∀ i l (t : Test (P i)) (CN : ExtendedBordismB T t.1.1) (l₁ l₂),
      C.IsGluing t.2.1 CN l₁ l₂ → ∃ LC : Skein.FramedLink (𝓡∂ (2 + 1)) CN.toBordismB.carrier,
        (LC : Set CN.toBordismB.carrier) = l₁ '' TC i l ∪ l₂ '' t.2.2.1)
    (hV : ∀ i v (F : PointFilling (P i)) (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂),
      F.2.1.IsGluing Z WZ j₁ j₂ →
        (P i).IsTangle WZ.toBordismB.outCollar (j₁ '' F.2.2.1 ∪ j₂ '' V i v))
    (hkeep : ∀ i (F : PointFilling (P i)) (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂)
      (h : F.2.1.IsGluing Z WZ j₁ j₂),
        ∑ v, c i v • mk p A (⟨F.1, WZ, _, hV i v F WZ j₁ j₂ h⟩ : PointFilling (P i)) = mk p A F)
    (hdiag : ∀ i (F : PointFilling (P i)) (t : Test (P i)) (WZ : ExtendedBordismB F.1.1 S)
      (j₁ j₂) (X : ExtendedBordismB F.1.1 t.1.1) (k₁ k₂),
      F.2.1.IsGluing Z WZ j₁ j₂ → WZ.IsGluing t.2.1 X k₁ k₂ →
      ∀ z : J i → J' i → ℂ,
        (∀ l l', ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
          (L : Set X.toBordismB.carrier) =
            k₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (i₁ '' TD i l ∪ i₂ '' TC i l')) ∪ k₂ '' t.2.2.1 ∧
          IsExtendedValue p A X L (z l l')) →
        ∃ w : J'' i → ℂ,
          (∀ v, ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
            (L : Set X.toBordismB.carrier) =
              k₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' V i v) ∪ k₂ '' t.2.2.1 ∧
            IsExtendedValue p A X L (w v)) ∧
          ∑ l, ∑ l', a i l * b i l' * z l l' = s i * ∑ v, c i v * w v)
    (hoff : ∀ i j, i ≠ j → ∀ (F : PointFilling (P i)) (t : Test (P j))
      (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂) (X : ExtendedBordismB F.1.1 t.1.1) (k₁ k₂),
      F.2.1.IsGluing Z WZ j₁ j₂ → WZ.IsGluing t.2.1 X k₁ k₂ →
      ∀ z : J i → J' j → ℂ,
        (∀ l l', ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
          (L : Set X.toBordismB.carrier) =
            k₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (i₁ '' TD i l ∪ i₂ '' TC j l')) ∪ k₂ '' t.2.2.1 ∧
          IsExtendedValue p A X L (z l l')) →
        ∑ l, ∑ l', a i l * b j l' * z l l' = 0) :
    ∃ (Λ : ∀ i, (PointFilling (P i) →₀ ℂ) →ₗ[ℂ] Canon.bhmvSpace θ T.toOther)
      (act : ∀ i, (PointFilling (P i) →₀ ℂ) →ₗ[ℂ] PointFilling (P i) →₀ ℂ),
      (∀ i x, mkLinear p A (P i) (act i x) = mkLinear p A (P i) x) ∧
      ∀ j (t : Test (P j)), ∃ (ev : Canon.bhmvSpace θ T.toOther →ₗ[ℂ] ℂ) (r : ℂ), r ≠ 0 ∧
        (∀ x, ev (Λ j x) = r * testEval p A t (act j x)) ∧ ∀ i ≠ j, ∀ x, ev (Λ i x) = 0 := by
  classical
  choose FD e₁ e₂ hFD using fun i (F : PointFilling (P i)) =>
    ExtendedBordismB.exists_extendedGluing F.2.1 D
  choose FZ j₁ j₂ hFZ using fun i (F : PointFilling (P i)) =>
    ExtendedBordismB.exists_extendedGluing F.2.1 Z
  choose LD hLD using fun i l (F : PointFilling (P i)) =>
    hD i l F (FD i F) (e₁ i F) (e₂ i F) (hFD i F)
  let x : ∀ i, PointFilling (P i) → J i → Canon.bhmvSpace θ T.toOther := fun i F l =>
    haveI := F.1.2
    Canon.bhmvSpace.vector θ (fillingLinked (FD i F) (LD i l F))
  let Λ : ∀ i, (PointFilling (P i) →₀ ℂ) →ₗ[ℂ] Canon.bhmvSpace θ T.toOther := fun i =>
    Finsupp.linearCombination ℂ fun F => ∑ l, a i l • x i F l
  let act : ∀ i, (PointFilling (P i) →₀ ℂ) →ₗ[ℂ] PointFilling (P i) →₀ ℂ := fun i =>
    Finsupp.linearCombination ℂ fun F => ∑ v, Finsupp.single
      (⟨F.1, FZ i F, _, hV i v F (FZ i F) (j₁ i F) (j₂ i F) (hFZ i F)⟩ : PointFilling (P i))
      (c i v)
  refine ⟨Λ, act, fun i y => ?_, fun j t => ?_⟩
  · induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => simp [map_add, h, h']
    | single F r =>
      simp only [act, Finsupp.linearCombination_single, map_smul, map_sum, mkLinear_single]
      exact congrArg (r • ·) ((Finset.sum_congr rfl fun v _ => mkLinear_single _ (c i v)).trans
        (hkeep i F (FZ i F) (j₁ i F) (j₂ i F) (hFZ i F)))
  have := t.1.2
  obtain ⟨CN, l₁, l₂, hCN⟩ := ExtendedBordismB.exists_extendedGluing C t.2.1
  choose LC hLC using fun l => hC j l t CN l₁ l₂ hCN
  let ev : Canon.bhmvSpace θ T.toOther →ₗ[ℂ] ℂ :=
    ∑ l', b j l' • Canon.bhmvSpace.evaluate θ (CN.toLinked (LC l')).withEmptyTarget
  have hev : ∀ i (F : PointFilling (P i)) (X : ExtendedBordismB F.1.1 t.1.1) (k₁ k₂),
      (FZ i F).IsGluing t.2.1 X k₁ k₂ → ∃ z : J i → J' j → ℂ,
      (∀ l l', ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
        (L : Set X.toBordismB.carrier) = k₁ '' (j₁ i F '' F.2.2.1 ∪
          j₂ i F '' (i₁ '' TD i l ∪ i₂ '' TC j l')) ∪ k₂ '' t.2.2.1 ∧
        IsExtendedValue p A X L (z l l')) ∧
      ∀ r, ev (Λ i (Finsupp.single F r)) = r * ∑ l, ∑ l', a i l * b j l' * z l l' := by
    intro i F X k₁ k₂ hX
    have := F.1.2
    refine ⟨fun l l' => θ ((fillingLinked (FD i F) (LD i l F)).comp
      (CN.toLinked (LC l')).withEmptyTarget),
      fun l l' => theta_cut_eq hp hA hθ hDC (hFZ i F) hX (hFD i F) (hLD i l F) hCN (hLC l'),
      fun r => ?_⟩
    simp only [Λ, ev, x, Finsupp.linearCombination_single, map_smul, map_sum, LinearMap.sum_apply,
      LinearMap.smul_apply, Canon.bhmvSpace.evaluate_vector, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
  refine ⟨ev, s j, hs j, fun y => ?_, fun i hi y => ?_⟩
  · induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => simp [map_add, h, h', mul_add]
    | single F r =>
      obtain ⟨X, k₁, k₂, hX⟩ := ExtendedBordismB.exists_extendedGluing (FZ j F) t.2.1
      obtain ⟨z, hz, he⟩ := hev j F X k₁ k₂ hX
      obtain ⟨w, hw, hsum⟩ := hdiag j F t (FZ j F) _ _ X k₁ k₂ (hFZ j F) hX z hz
      simp only [act, Finsupp.linearCombination_single, map_smul, map_sum, he,
        hsum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      obtain ⟨L, hL, hv⟩ := hw v
      refine Eq.trans ?_ (congrArg (fun q => s j * (r * q)) (testEval_single t
        (⟨F.1, FZ j F, _, hV j v F (FZ j F) (j₁ j F) (j₂ j F) (hFZ j F)⟩ : PointFilling (P j))
        (c j v)).symm)
      rw [testValue_eq hp hA (t := t) (F := (⟨F.1, FZ j F, _,
        hV j v F (FZ j F) (j₁ j F) (j₂ j F) (hFZ j F)⟩ : PointFilling (P j)))
        ⟨X, L, k₁, k₂, hX, hL, hv⟩]
      ring
  · induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => simp [map_add, h, h']
    | single F r =>
      obtain ⟨X, k₁, k₂, hX⟩ := ExtendedBordismB.exists_extendedGluing (FZ i F) t.2.1
      obtain ⟨z, hz, he⟩ := hev i F X k₁ k₂ hX
      rw [he, hoff i j hi F t (FZ i F) _ _ X k₁ k₂ (hFZ i F) hX z hz, mul_zero]

end WRT.PointFilling

end
