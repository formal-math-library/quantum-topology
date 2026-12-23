/-
Coherent systems for triangles are orientations of the determinant lines of their operators.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.Signs.Triangle.OperatorLinear
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.Supplements.DeterminantLine.Transport
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Orientations of triangles and determinant lines

The library writes an orientation of the determinant line of an operator by the signs of its
framings.  For the operators over a class of Whitney triangles this is compared here with the
determinant lines themselves.

## Main results

* `FarFloer.ContactIndependence.forall_detLineSign_iff_exists_ray`: the signs of framings which
  respect `DetLineSign` are the continuous sections of the orientations of the determinant lines.
* `FarFloer.ContactIndependence.TriangleOrientation.exists_ray_hasTriangleSign_iff`: the sign of a
  rigid triangle compares the orientation of its determinant line with the canonical one.
-/

open scoped Manifold ContDiff
open Set SingularInstanton HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Module
open Supplements.DeterminantLine
open FarFloer.Signs (triangleSectionSubmodule triangleTargetSubmodule isLinearMap_triangleOperator)

noncomputable section

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {D : U → T} {hD : IsLinearMap ℝ fun u : U0 => D u}

/-- The determinant line of a vector space is not zero. -/
theorem nontrivial_detLine (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Nontrivial (detLine ℝ V) := by
  by_cases h : Module.Finite ℝ V
  · exact ⟨_, 0, FurtherNotions.OrientationTransport.wedge_ne_zero (finBasis ℝ V)⟩
  · have e : detLine ℝ V = ⋀[ℝ]^0 V := by rw [detLine, finrank_of_not_finite h]
    exact (Equiv.cast e).nontrivial_congr.2 (exteriorPower.zeroEquiv ℝ V).toEquiv.nontrivial

variable (hD T0) in
/-- The determinant line of a linear map has an orientation. -/
theorem nonempty_ray : Nonempty (Ray ℝ (Line hD T0)) := by
  have := nontrivial_detLine (kernel hD)
  have := nontrivial_detLine (T0 ⧸ image hD T0)
  have : Nontrivial (Line hD T0) := FaithfullyFlat.lTensor_nontrivial ℝ _ _
  infer_instance

/-- An induced orientation, written by a multiple of another one. -/
theorem IsInducedBy.smul_of_eq {f : Border U T} {o o' : Ray ℝ (Line hD T0)} {σ τ : ℤˣ}
    (h : IsInducedBy f (σ • o)) (ho : τ • o = o') : IsInducedBy f ((σ * τ) • o') := by
  rwa [← ho, smul_smul, mul_assoc, Int.units_mul_self, mul_one]

end Supplements.DeterminantLine

namespace FarFloer.ContactIndependence

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The *determinant line* `det (ker D) ⊗ (det (coker D))^*` of the operator `D` of the
representative `r` on the triangle, for the family `K`. -/
abbrev TriangleLine (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) : Type _ :=
  Line (isLinearMap_triangleOperator r K) (triangleTargetSubmodule d)

/-- The border with no unknown and no equation frames the isomorphisms. -/
theorem isFraming_noBorder_iff {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {U0 T0 : Set (ℝ × ℝ → Fin d → ℂ)} {Q0 : Set ((ℝ × ℝ → Fin d → ℂ) → ℝ)} :
    (noBorder d).IsFraming D U0 T0 Q0 ↔ ∀ η ∈ T0, ∃! ξ, ξ ∈ U0 ∧ D ξ = η := by
  have e (ξ : ℝ × ℝ → Fin d → ℂ) (q : Fin 0 → ℝ) (η : ℝ × ℝ → Fin d → ℂ) (y : Fin 0 → ℝ) :
      Border.extend D (noBorder d).ψ (noBorder d).Q (noBorder d).M (ξ, q) = (η, y) ↔ D ξ = η := by
    refine ⟨fun h => (add_zero _).symm.trans (congrArg Prod.fst h),
      fun h => Prod.ext ((add_zero _).trans h) (Subsingleton.elim (α := Fin 0 → ℝ) _ _)⟩
  refine ⟨fun h η hη => ?_, fun h => ⟨fun j => Fin.elim0 j, fun i => Fin.elim0 i,
    fun _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _,
    fun _ _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _, fun η hη y => ?_⟩⟩
  · obtain ⟨⟨ξ, q⟩, ⟨hξ, hx⟩, hu⟩ := h.2.2.2.2 η hη Fin.elim0
    exact ⟨ξ, ⟨hξ, (e _ _ _ _).1 hx⟩, fun ξ' h' => congrArg Prod.fst
      (hu (ξ', q) ⟨h'.1, (e _ _ _ _).2 h'.2⟩)⟩
  · obtain ⟨ξ, ⟨hξ, hx⟩, hu⟩ := h η hη
    exact ⟨(ξ, Fin.elim0), ⟨hξ, (e _ _ _ _).2 hx⟩, fun x hx' => Prod.ext
      (hu _ ⟨hx'.1, (e _ _ _ _).1 hx'.2⟩) (Subsingleton.elim (α := Fin 0 → ℝ) _ _)⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}

/-- **Orientations of the determinant line bundle over a class of triangles.**  Let `sgn` give a
sign `1` or `-1` to every framing of an operator over the class `ψ`.  These signs respect
`DetLineSign`, as those of a coherent system do, if and only if they are a continuous section of the
orientations of the determinant lines `det (ker D) ⊗ (det (coker D))^*` of the operators `D` over
`ψ`.  That is, there are orientations `ν K r` of these lines such that

* a framing with the sign `σ` induces the orientation `σ • ν K r`;
* along every deformation of operators over `ψ`, a continuous family of orientations that begins
  with the one of `ν` ends with the one of `ν`;
* if an operator is written in two frames along its map, then a framing induces the orientation of
  `ν` in the one frame exactly if it does in the other. -/
theorem forall_detLineSign_iff_exists_ray (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X))
    {x y v : X} (ψ : TriangleClass Tα Tβ Tγ x y v)
    {sgn : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → StripRep d X → StripBorder d → ℤ}
    (hs : ∀ K r b, IsFramingOver 𝒦 ψ K r b → sgn K r b = 1 ∨ sgn K r b = -1) :
    (∀ K r b K' r' b' σ, DetLineSign 𝒦 ψ K r b K' r' b' σ → sgn K' r' b' = σ * sgn K r b) ↔
      ∃ ν : ∀ K r, Ray ℝ (TriangleLine K r),
        (∀ K r b, IsFramingOver 𝒦 ψ K r b → ∀ σ : ℤˣ, sgn K r b = σ ↔ IsInducedBy b (σ • ν K r)) ∧
        (∀ (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ → StripRep d X),
          (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒦 ∧ IsOverTriangle (r τ) (K τ) ψ) →
          ContinuousOn K (Icc 0 1) → IsContinuousTriangleFamily r K x y v →
          ∀ μ : ∀ τ ∈ Icc (0 : ℝ) 1, Ray ℝ (TriangleLine (K τ) (r τ)),
            IsContinuousOrientation (triangleForms d) μ →
            μ 0 (by simp) = ν (K 0) (r 0) → μ 1 (by simp) = ν (K 1) (r 1)) ∧
        ∀ K r r' b, IsFramingOver 𝒦 ψ K r b →
          IsFramingOver 𝒦 ψ K r' (b.transport (r.reframe r' 0) (r'.reframe r 0)) →
          (∀ p ∈ triangleStrip, r'.map p = r.map p) →
          (∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
            triangleOperator r' K (r.reframe r' 0 ξ) p =
              r.reframe r' 0 (triangleOperator r K ξ) p) →
          (IsInducedBy b (ν K r) ↔
            IsInducedBy (b.transport (r.reframe r' 0) (r'.reframe r 0)) (ν K r')) := by
  have hu {K r b} (hb : IsFramingOver 𝒦 ψ K r b) : ∃ τ : ℤˣ, sgn K r b = τ := by
    rcases hs K r b hb with h | h
    exacts [⟨1, h⟩, ⟨-1, h⟩]
  constructor
  · intro H
    have hν (K r) : ∃ ν : Ray ℝ (TriangleLine K r), ∀ b, IsFramingOver 𝒦 ψ K r b →
        ∀ σ : ℤˣ, sgn K r b = σ ↔ IsInducedBy b (σ • ν) := by
      by_cases h : ∃ b, IsFramingOver 𝒦 ψ K r b
      · obtain ⟨b₀, hb₀⟩ := h
        obtain ⟨τ, hτ⟩ := hu hb₀
        obtain ⟨o, ho⟩ := exists_isInducedBy (hD := isLinearMap_triangleOperator r K)
          (T0 := triangleTargetSubmodule d) (f := b₀) ⟨hb₀.2.2.1, fun _ => trivial, hb₀.2.2.2.2⟩
        refine ⟨τ • o, fun b hb σ => ?_⟩
        obtain ⟨ρ, hρ⟩ := isUnit_relSign (U0 := triangleSectionSubmodule d)
          (T0 := triangleTargetSubmodule d) (isLinearMap_triangleOperator r K) hb₀.2.2 hb.2.2
        rw [smul_smul, isInducedBy_smul_iff hb₀.2.2 hb.2.2 ho,
          H K r b₀ K r b ρ (.compare K r b₀ b ρ hb₀ hb hρ.symm), hτ, ← Units.val_mul, Units.val_inj]
        refine Iff.trans ?_ (Iff.of_eq (congrArg (· = ((σ * τ : ℤˣ) : ℤ)) hρ))
        rw [Units.val_inj]
        exact ⟨fun h => by rw [← h, mul_assoc, Int.units_mul_self, mul_one], fun h => by
          rw [h, mul_assoc, Int.units_mul_self, mul_one]⟩
      · obtain ⟨o⟩ := nonempty_ray (triangleTargetSubmodule d) (isLinearMap_triangleOperator r K)
        exact ⟨o, fun b hb => absurd ⟨b, hb⟩ h⟩
    choose ν hν using hν
    refine ⟨ν, hν, fun K r hK hKc hr μ hμ h0 => ?_, fun K r r' b hb hb' hm ho => ?_⟩
    · obtain ⟨N, t, g, ht₀, ht₁, hm, hg⟩ := id hμ
      obtain ⟨hg₀, σ₀, hσ₀⟩ := hg 0
      obtain ⟨hg₁, σ₁, hσ₁⟩ := hg (Fin.last N)
      have h₀ : (0 : ℝ) ∈ Icc (t (Fin.castSucc 0)) (t (Fin.succ 0)) :=
        ⟨ht₀.le, ht₀.ge.trans (hm.monotone (Fin.castSucc_le_succ (0 : Fin (N + 1))))⟩
      have h₁ : (1 : ℝ) ∈ Icc (t (Fin.last N).castSucc) (t (Fin.last N).succ) :=
        ⟨(hm.monotone (Fin.castSucc_le_succ (Fin.last N))).trans ht₁.le, ht₁.ge⟩
      have hb : IsFramingOver 𝒦 ψ (K 0) (r 0) (g 0) :=
        ⟨(hK 0 (by simp)).1, (hK 0 (by simp)).2, hg₀.1 0 h₀⟩
      have hb' : IsFramingOver 𝒦 ψ (K 1) (r 1) (g (Fin.last N)) :=
        ⟨(hK 1 (by simp)).1, (hK 1 (by simp)).2, hg₁.1 1 h₁⟩
      have hi := hσ₀ 0 (by simp) h₀
      have hi' := hσ₁ 1 (by simp) h₁
      have hT := (transportSign_iff_exists_ray (σ₁ * σ₀)).2 ⟨hb.2.2, hb'.2.2, _, _, hμ.smul σ₀, hi,
        by rwa [smul_smul, mul_assoc, Int.units_mul_self, mul_one]⟩
      have h := H _ _ _ _ _ _ _ (.deform K r _ _ _ hK hKc hr hb hb' hT)
      rw [(hν _ _ _ hb σ₀).2 (h0 ▸ hi), ← Units.val_mul, mul_assoc, Int.units_mul_self,
        mul_one] at h
      exact smul_left_cancel σ₁ (hi'.unique hb'.2.2 ((hν _ _ _ hb' σ₁).1 h))
    · have h := H K r b K r' _ 1 (.reframe K r r' b hb hb' hm ho)
      rw [Units.val_one, one_mul] at h
      rw [← one_smul ℤˣ (ν K r), ← one_smul ℤˣ (ν K r'), ← hν K r b hb, ← hν K r' _ hb', h]
  · rintro ⟨ν, hν, hc, hr⟩ K r b K' r' b' σ h
    induction h with
    | compare K r b b' σ hb hb' h =>
      obtain ⟨τ, hτ⟩ := hu hb
      rw [hτ, ← Units.val_mul, hν K r b' hb', ← smul_smul]
      exact (isInducedBy_smul_iff hb.2.2 hb'.2.2 ((hν K r b hb τ).1 hτ) σ).2 h
    | deform K r b b' σ hK hKc hrc hb hb' h =>
      obtain ⟨τ, hτ⟩ := hu hb
      obtain ⟨-, -, _, o, ho, ho₀, ho₁⟩ := (transportSign_iff_exists_ray
        (U0 := triangleSectionSubmodule d) (T0 := triangleTargetSubmodule d) σ).1 h
      have h₀ := ho₀.unique hb.2.2 ((hν _ _ _ hb τ).1 hτ)
      have h₁ := hc K r hK hKc hrc _ (ho.smul τ)
        (by rw [h₀, smul_smul, Int.units_mul_self, one_smul])
      rw [hτ, ← Units.val_mul]
      exact (hν _ _ _ hb' _).2 (ho₁.smul_of_eq h₁)
    | reframe K r r' b hb hb' hm ho =>
      have h := hr K r r' b hb hb' hm ho
      rw [← one_smul ℤˣ (ν K r), ← one_smul ℤˣ (ν K r'), ← hν K r b hb, ← hν K r' _ hb'] at h
      rw [Units.val_one] at h ⊢
      rw [one_mul]
      rcases hs K r b hb with e | e
      · rw [e, h.1 e]
      · rw [e, (hs K r' _ hb').resolve_left fun e' => by simp [h.2 e'] at e]
    | trans K K' K'' r r' r'' b b' b'' σ σ' _ _ ih ih' =>
      rw [ih', ih, Units.val_mul]
      ring

/-- **The sign of a rigid triangle by orientations of determinant lines.**  Over each class `ψ` a
coherent system of orientations of triangles is a family `ν` of orientations of the determinant
lines of the operators: a framing with the sign `σ` induces `σ • ν`.  A triangle has the sign `ε`
if and only if a linearisation along it is an isomorphism and the canonical orientation of the
determinant line of an isomorphism is `ε • ν`. -/
theorem TriangleOrientation.exists_ray_hasTriangleSign_iff
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {oab : CoherentOrientation 𝒥ab Tα Tβ}
    {obc : CoherentOrientation 𝒥bc Tβ Tγ} {oac : CoherentOrientation 𝒥ac Tα Tγ}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)}
    {v : ↥(Tα ∩ Tγ)} (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) :
    ∃ ν : ∀ K r, Ray ℝ (TriangleLine K r),
      (∀ K r b, IsFramingOver 𝒦 ψ K r b →
        ∀ σ : ℤˣ, o.sign ψ K r b = σ ↔ IsInducedBy b (σ • ν K r)) ∧
      ∀ K u (ε : ℤˣ), o.HasTriangleSign K ψ u ε ↔
        K ∈ 𝒦 ∧ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ ∧
          ∃ r : StripRep d X, IsOverTriangle r K ψ ∧
            (∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p)) ∧
            IsTriangleLinearization r K ∧
            (∀ η ∈ triangleTargets d, ∃! ξ, ξ ∈ triangleSections d ∧ triangleOperator r K ξ = η) ∧
            IsInducedBy (noBorder d) (ε • ν K r) := by
  obtain ⟨ν, hν, -⟩ := (forall_detLineSign_iff_exists_ray 𝒦 ψ (sgn := o.sign ψ)
    fun K r b => o.isCoherent.eq_one_or ψ K r b trivial).1 fun K r b K' r' b' σ =>
      o.isCoherent.eq_mul ψ K r b K' r' b' σ trivial
  refine ⟨ν, hν, fun K u ε => ⟨?_, ?_⟩⟩
  · rintro ⟨hK, hu, r, b, hr, hmap, hlin, hm, hn, hb, hε⟩
    obtain rfl := eq_noBorder hm hn
    exact ⟨hK, hu, r, hr, hmap, hlin, isFraming_noBorder_iff.1 hb, (hν K r _ ⟨hK, hr, hb⟩ ε).1 hε⟩
  · rintro ⟨hK, hu, r, hr, hmap, hlin, hb, hε⟩
    have hb' := isFraming_noBorder_iff (Q0 := triangleForms d) |>.2 hb
    exact ⟨hK, hu, r, noBorder d, hr, hmap, hlin, rfl, rfl, hb', (hν K r _ ⟨hK, hr, hb'⟩ ε).2 hε⟩

end FarFloer.ContactIndependence
