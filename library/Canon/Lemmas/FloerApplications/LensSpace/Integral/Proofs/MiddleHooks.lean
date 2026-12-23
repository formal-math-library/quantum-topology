/-
Lemmas only: a middle class of a winding diagram makes its hook one-dimensional modulo each prime.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.HookChoice
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ClassHook
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.LensClasses
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SurgerySystems
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SystemGauge
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SurgeryAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingBreakings
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingFrameExists

/-!
# The hook of a middle class

Let the surgery of slope `a + b + 1` along the tube of a frame be a lens space, and let a label
that classes keep have a class over the generators of the knot's diagram with the turns of `t`.
Then at generic paths of the knot's diagram near the complex structure, for every system of
orientations, the hook of `t` in the signed full complex has one-dimensional homology modulo every
prime (Ozsváth and Szabó, Theorem 4.4, with signs).

## Main results

* `FarFloer.LensSpace.exists_middle_hook_eq_one`: the hook.
-/

noncomputable section

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FarFloer.Signs FarFloer.ContactIndependence KnotFloer FloerAnalysis.BP
open Metric (sphere)
open scoped Manifold ContDiff Topology Real ENNReal

namespace FarFloer.LensSpace

/-- **A class of one-dimensional homology gives its hook one.**  An isomorphism of the class over
the integers with the map of a hook passes to the hook the dimension of the class modulo a
prime. -/
theorem regionDim_hook_eq_one_of_equiv {G X : Type*} [Finite G] [Finite X] {A : G → ℤ} {t : ℤ}
    {l : ℕ} [Fact l.Prime] {D : (G × ℤ →₀ ZMod l) →ₗ[ZMod l] (G × ℤ →₀ ZMod l)}
    {d : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)} {P : Set X} (δ : (P →₀ ℤ) →ₗ[ℤ] (P →₀ ℤ))
    (hδ : ∀ x y, δ (single x 1) y = d (single (x : X) 1) y)
    (H : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ))
    (hH : ∀ v w,
      D (single (v, min 0 (t - A v)) 1) (w, min 0 (t - A w)) = (H (single v 1) w : ZMod l))
    (E : (P →₀ ℤ) ≃ₗ[ℤ] (G →₀ ℤ)) (hE : ∀ u, E (δ u) = H (E u))
    (hP : Nat.card P = 2 * blockRank (reduceMod d l) P + 1) :
    regionDim D A {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} = 1 := by
  classical
  obtain ⟨E₁, hE₁⟩ := exists_equiv_cast (R := ZMod l) E hE (reduceMod δ l) (reduceMod H l)
    (fun x y => by simp [reduceMod]) (fun v w => by simp [reduceMod])
  obtain ⟨Ψ, hsurj, hinj, hchain⟩ := exists_intertwine_hook (D := D) (A := A) (s := t)
    (d := reduceMod d l) (reduceMod δ l) (fun x y => by simp [reduceMod, hδ]) (reduceMod H l)
    (fun v w => by simp [reduceMod, hH]) E₁ hE₁
  have hf : Injective fun x : G => (x, min 0 (t - A x)) := fun x y h => congrArg Prod.fst h
  have hS : regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} =
      range fun x : G => (x, min 0 (t - A x)) := by
    ext ⟨x, a⟩
    show max a (a + A x - t) = 0 ↔ ∃ y, (y, min 0 (t - A y)) = (x, a)
    refine ⟨fun h => ⟨x, Prod.ext rfl (by simp only; omega)⟩, ?_⟩
    rintro ⟨y, hy⟩
    cases hy
    omega
  have hc : Nat.card P = Nat.card G := Nat.card_congr
    ((Finsupp.basisSingleOne.map E).indexEquiv Finsupp.basisSingleOne)
  have hg : Nat.card (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} : Set (G × ℤ)) =
      Nat.card G := by
    rw [hS]
    exact Nat.card_range_of_injective hf
  rw [regionDim, hg, blockRank_eq_of_intertwine Ψ hsurj hinj hchain, ← hc, hP]
  omega

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} {Hb H : Fin d → ℝ → ℝ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {q : ℤ}

/-- **The hook of a middle class.**  At generic paths of the knot's diagram near the complex
structure, for every system of orientations and every prime, the hook of a middle class of a lens
space surgery has one-dimensional homology. -/
theorem exists_middle_hook_eq_one (hends : HasSignedEnds) (hhat : Based.HasHatSignedEnds)
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hK : ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)
    (hfd : ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K')
    (hT : T.IsZeroFramed)
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) oN)
    (hDZ : ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf oN)
    (hq : IsCoprime ((a + b + 1 : ℕ) : ℤ) q) (e : Manifold3.LensSpace (a + b + 1) q ≃ₜ N)
    (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
    {lab : (F.tripleW a b).Generator 0 1 → ZMod (a + b + 1)}
    (hlab : ∀ x y, Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.winding a b)) x.1 y.1) → lab y = lab x)
    (hodd : ∀ l, Odd (Nat.card {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))}))
    {r : ZMod (a + b + 1)} {t : ℤ}
    (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
      {x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))})
    (hE : ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
      v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
      t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
      (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
        (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) :
    ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
      ∃ P : (F.tripleW a b).PathOn → Prop,
        (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P ∧
        ∀ J₂ ∈ O, (Δ.pairData 0 2 (by decide)).IsPath J₂ → P J₂ →
          ∀ (o₂ : CoherentOrientation {P : (F.tripleW a b).PathOn |
              (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath P}
              (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 2)))
            (l : ℕ) [Fact l.Prime],
            regionDim (signedKnotDifferential (D := (F.tripleW a b).pair 0 2 (by decide)) o₂ J₂
                (ZMod l)) (fun v => F.coreGrading Hb v.1)
              {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} = 1 := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  -- the diagrams and their periodic domains
  obtain ⟨Q, K', circ, lo, hi, ch, sq, hfar, hwQ, hzQ, hband⟩ := hfd
  have hHK : Disjoint F.halfBands K' := disjoint_left.2 fun x hx hxK => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hband j p (abs_le.2 hp.2) hxK
  have hn : ((a + b + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have hDW := F.isDiagramOf_tripleW a b hDZ
  have hadmW := isAdmissible_of_isOrientedDehnSurgery hT hn hN hDW rfl
  have hadmZ := isAdmissible_of_isOrientedDehnSurgery hT hn hN hDZ rfl
  have hnull := fun f hf => F.eq_zero_of_isPeriodicDomain (a := a) (b := b) (f := f) hT hn hN hDZ hf
  set D₂ := (F.tripleW a b).pair 0 2 (show (0 : Fin 3) ≠ 2 by decide)
  have : Subsingleton (Fin D₂.k) := inferInstanceAs (Subsingleton (Fin 1))
  have hD₂ : D₂.IsDiagramOf (Manifold.sphereOrientation 3) := by
    obtain ⟨H₁, H₂, ι, hc, -⟩ := hK
    exact ⟨H₁, H₂, ι, hc⟩
  have hR : IsRigid D₂ (∅ : Finset D₂.Surface) :=
    ⟨fun _ _ => Finset.sum_empty, fun _ hf _ =>
      hD₂.eq_zero_of_forall_isNull rfl Diag.isNull_sphere_three hf⟩
  obtain ⟨M, hM⟩ := D₂.exists_grading_of_periodic_null ⟨0, one_pos⟩
    fun f hf p hp => hR.eq_zero f hf (fun x hx => absurd hx (Finset.notMem_empty x)) p
      (fun h => hp h)
  -- the class of the lens space at generic paths
  have hclass : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath fun J =>
      ∀ l : Nat.Primes, haveI : Fact (l : ℕ).Prime := ⟨l.2⟩;
        ∀ (or : CoherentOrientation {P : (F.tripleW a b).PathOn |
          (Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide)).IsPath P}
          (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 1))),
        Nat.card (lab ⁻¹' {r} : Set ((F.tripleW a b).Generator 0 1)) =
          2 * blockRank (reduceMod
            (blockedDifferential (D := (F.tripleW a b).pair 0 1 (by decide)) ∅ or J) (l : ℕ))
            (lab ⁻¹' {r}) + 1 :=
    (Δ.pairData 0 1 (by decide)).holdsForGenericPath_forall fun l => by
      have : Fact (l : ℕ).Prime := ⟨l.2⟩
      obtain ⟨G, hG, hGd, h⟩ := holdsForGenericPath_class_lensSpace
        (D := (F.tripleW a b).pair 0 1 (by decide)) hends hhat hq e
        (isRationalHomologySphere_and_firstHomologyOrder hT hn hN).1 rfl hDW
        (Δ.pairData 0 1 (by decide)) l (ZMod.card _) lab hlab hodd
      exact ⟨G, hG, hGd, fun J hJ or => h J hJ or r⟩
  obtain ⟨O₁₂, hO₁₂, P₁₂, hP₁₂, hθ⟩ := exists_thetaSystems F a b Δ
  obtain ⟨O, hO, hchoice⟩ := exists_hook_choice hW hadmW hadmZ Δ hz hclass hP₁₂ hO₁₂
  refine ⟨O, hO, fun J₂ => ∀ c : Bool, cond c (Δ.IsGoodPath 4 0 2 (by decide) J₂)
    ((F.zData Δ hz).IsGoodPath 4 0 2 (by decide) J₂), ?_, fun J₂ hJ₂ _ hg o₂ l hl => ?_⟩
  · exact (Δ.pairData 0 2 (by decide)).holdsForGenericPath_forall (Bool.forall_bool.2
      ⟨(F.zData Δ hz).holdsForGenericPath_isGoodPath (p := 4) (by norm_num) (by norm_num) _
          (F.isAdmissible_knotPair_z hK),
        Δ.holdsForGenericPath_isGoodPath (p := 4) (by norm_num) (by norm_num) _
          (F.isAdmissible_knotPair_w hK)⟩)
  obtain ⟨J, rfl, hJ₁P, hJ₁₂P, hJ₁₂O, hgood, L, hregW, hregZ, hone⟩ :=
    hchoice J₂ hJ₂ (hg true) (hg false)
  have hpath : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) :=
    fun i j h => (hgood i j h).1.path
  -- the systems
  obtain ⟨obc, hcW, hcZ⟩ := hθ _ hJ₁₂O (hpath 1 2 (by decide)) hJ₁₂P
  obtain ⟨oab⟩ := nonempty_pointedOrientation (Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide))
  obtain ⟨oac, hsys⟩ := exists_surgerySystem F a b hasTamedTriangleSystems hnull Δ oab obc
  obtain ⟨𝒦, G, h𝒦, ⟨o⟩⟩ := hsys _ _ _ (hpath 0 1 (by decide)) (hpath 1 2 (by decide))
    (hpath 0 2 (by decide))
  obtain ⟨-, T', -, hfam⟩ := id hregW
  -- the class and the hook over the integers
  have : Finite D₂.Generator := D₂.finite_generator
  have : Finite {x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))} :=
    @Finite.of_equiv _ _ D₂.finite_generator E
  have : Finite ((F.tripleW a b).pair 0 1 (show (0 : Fin 3) ≠ 1 by decide)).Generator :=
    PointedDiagram.finite_generator _
  let dW := blockedDifferential (D := (F.tripleW a b).pair 0 1 (by decide)) ∅ oab (J 0 1)
  let pos : D₂.Generator → D₂.Generator × ℤ := fun v => (v, min 0 (t - F.coreGrading Hb v.1))
  let δ : ({x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))} →₀ ℤ) →ₗ[ℤ]
      ({x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))} →₀ ℤ) :=
    linearCombination ℤ fun x => equivFunOnFinite.symm fun y => dW (single x.1 1) y.1
  let Hint : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath P}
      (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 2)) →
      (D₂.Generator →₀ ℤ) →ₗ[ℤ] (D₂.Generator →₀ ℤ) := fun oo =>
    linearCombination ℤ fun v => equivFunOnFinite.symm fun w =>
      signedKnotEntry (D := D₂) oo (J 0 2) (pos v) (pos w)
  have hδ : ∀ x y, δ (single x 1) y = dW (single x.1 1) y.1 := fun x y => by simp [δ]
  have hH : ∀ oo v w, Hint oo (single v 1) w =
      signedKnotEntry (D := D₂) oo (J 0 2) (pos v) (pos w) := fun oo v w => by simp [Hint]
  obtain ⟨E₀, hE₀⟩ := exists_class_equiv_hook F hW Δ hz hadmZ (fun i j h => (hgood i j h).1)
    (fun i j h => (hgood i j h).2) hregW o (h𝒦 T' L hfam) hends hcW hcZ hM hnull hone hfar hHK
    hwQ hzQ (F.isAdmissibleDiagram_far hK) hlab E hE δ hδ (Hint oac) (hH oac)
  -- the given system differs by signs of the generators
  obtain ⟨s, hs⟩ := exists_signs_signedCount_eq_of_one
    (A := Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)) rfl hR oac o₂
  obtain ⟨E₂, hE₂⟩ := exists_equiv_of_signs (H' := Hint o₂) s
    (fun v w => (hH o₂ v w).trans ((hs _ _ _ _).trans
      (congrArg₂ (· * ·) Int.cast_id.symm (hH oac v w).symm))) E₀ hE₀
  -- read modulo the prime
  refine regionDim_hook_eq_one_of_equiv (d := dW) (P := lab ⁻¹' {r}) δ hδ (Hint o₂)
    (fun v w => ?_) E₂ hE₂ (hJ₁P ⟨l, hl.out⟩ oab)
  rw [hH]
  exact signedKnotDifferential_single_apply (D := D₂) o₂ (J 0 2) ⟨0, one_pos⟩ hM _ _ _

end FarFloer.LensSpace

end
