import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.GukovManolescu.PushedKnot
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TreeMove

/-!
# A surgery carries a tree of meridians

Let a surgery on some components of a tree of meridians give the 3-sphere.  The later components
that hang on one of them, or on a component left out, go to a tree of meridians again.

## Main results

* `Disproofs.GukovManolescu.exists_orientedTube`
* `Disproofs.GukovManolescu.isMeridianTree_pushed`
* `Disproofs.GukovManolescu.exists_meridian_pushed`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot Plumbing Manifold3

noncomputable section

namespace Disproofs.GukovManolescu

/-- A surgery map carries an oriented tube off the surgery link to an oriented tube. -/
theorem exists_orientedTube {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {n k : ℕ} {L : Link (𝓡 3) Y n} {T : Tube L}
    {p q : Fin n → ℤ} {g : Y → M} (hg : IsSurgeryMap oY T p q oM g) {K : Link (𝓡 3) Y k}
    (U : Tube K) (hU : U.PreservesOrientation oY) (hoff : ∀ i x, U i x ∈ L.complement) :
    ∃ (K' : Link (𝓡 3) M k) (U' : Tube K'), U'.PreservesOrientation oM ∧
      ∀ i x, U' i x = g (U i x) := by
  obtain ⟨K', U', h⟩ := hg.exists_tube U hoff
  refine ⟨K', U', fun i x => ?_, h⟩
  rw [show U' i = g ∘ U i from funext (h i)]
  exact (hg.contMDiffAt_preservesAt (hoff i x)).2.comp (g := g) (f := U i) (hU i x)
    ((hg.contMDiffAt_preservesAt (hoff i x)).1.mdifferentiableAt (by simp))
    ((U.contMDiff_self i).mdifferentiableAt (by simp))

variable {n k₁ k₂ : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  {par : ℕ → ℕ} {e₁ : Fin k₁ ↪ Fin n} {p q : Fin k₁ → ℤ}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The tube of the meridian of a later component is off the components of the surgery. -/
theorem mem_complement_sublink_of_lt {m : Fin n}
    (V : Tube (L.sublink (Fin.castLEEmb m.isLt.le))) (he : ∀ j, e₁ j < m) {c : Fin m.val}
    (hc : ∀ j, (e₁ j).val ≠ c.val) (x : ℝ × ℂ) : V c x ∈ (L.sublink e₁).complement := by
  rw [Link.mem_complement]
  intro j t h
  have hj : V ⟨e₁ j, he j⟩ (t, 0) = V c (x.1, x.2) := (V.core _ t).trans h
  exact hc j (congrArg Fin.val (V.injective hj).1)

/-- **A surgery carries a tree of meridians**: the components after those of the surgery, kept in
their order, when the parent of each but the first is among them. -/
theorem isMeridianTree_pushed (h : IsMeridianTree L par)
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink e₁) p q
      (Manifold.sphereOrientation 3) g)
    (e₂ : Fin k₂ ↪ Fin n) (he₂ : StrictMono e₂) (hlt : ∀ i j, e₁ i < e₂ j) {par' : ℕ → ℕ}
    (hpar : ∀ i : Fin k₂, i.val ≠ 0 →
      ∃ hlt : par' i < i.val, (e₂ ⟨par' i, hlt.trans i.isLt⟩).val = par (e₂ i))
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k₂}
    (hK : ∀ i t, K i t = g (L (e₂ i) t)) : IsMeridianTree K par' := by
  intro i hi
  obtain ⟨hltp, he⟩ := hpar i hi
  have hei : (e₂ i).val ≠ 0 := by
    have := he₂ (show (⟨par' i, hltp.trans i.isLt⟩ : Fin k₂) < i from hltp)
    rw [Fin.lt_def] at this
    omega
  obtain ⟨hp, V, hV, hL⟩ := h (e₂ i) hei
  let f : Fin i.val ↪ Fin (e₂ i).val :=
    ⟨fun a => ⟨e₂ (Fin.castLE i.isLt.le a), he₂ (show Fin.castLE i.isLt.le a < i from a.isLt)⟩,
      fun a c e => Fin.castLE_injective i.isLt.le (e₂.injective (Fin.ext (congrArg Fin.val e :)))⟩
  obtain ⟨K', U, hU, hUg⟩ := exists_orientedTube hg (V.sublink f) (fun a => hV (f a)) fun a x =>
    mem_complement_sublink_of_lt V (fun j => hlt j i)
      (fun j => (Fin.lt_def.1 (hlt j (Fin.castLE i.isLt.le a))).ne) x
  refine ⟨hltp, U.copy _ fun a t => ?_, hU, fun t => ?_⟩
  · rw [← U.core, hUg]
    exact (hK _ t).trans (congrArg g (V.core (f a) t).symm)
  · rw [hK, hL]
    refine Eq.trans ?_ (hUg _ _).symm
    exact congrArg (fun c => g (V c (0, Complex.exp (t * Complex.I)))) (Fin.ext he.symm)

/-- The component after those of the surgery that hangs on a component left out goes to a meridian
of an oriented tube. -/
theorem exists_meridian_pushed (h : IsMeridianTree L par)
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink e₁) p q
      (Manifold.sphereOrientation 3) g)
    {b : Fin n} (hb : b.val ≠ 0) (hlt : ∀ i, e₁ i < b) (hpar : ∀ i, (e₁ i).val ≠ par b) :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Tube K),
      U.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        ∀ t : ℝ, U 0 (0, Complex.exp (t * Complex.I)) = g (L b t) := by
  obtain ⟨hp, V, hV, hL⟩ := h b hb
  let f : Fin 1 ↪ Fin b.val := ⟨fun _ => ⟨par b, hp⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨K, U, hU, hUg⟩ := exists_orientedTube hg (V.sublink f) (fun a => hV (f a)) fun a x =>
    mem_complement_sublink_of_lt V hlt hpar x
  exact ⟨K, U, hU, fun t => (hUg _ _).trans (congrArg g (hL t).symm)⟩

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
