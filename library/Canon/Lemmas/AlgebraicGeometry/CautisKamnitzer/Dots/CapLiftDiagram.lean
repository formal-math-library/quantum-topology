/-
Deformed cap and cup correspondences on the deformed diagrams.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CapLift
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLocusDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusIdeal

/-!
# Deformed cap and cup correspondences on the deformed diagrams

On the product of the deformed varieties in the directions `c` and `capInsert j a c` the deformed
correspondences of a cap and of a cup are equivariant closed subschemes.  On every product of opens
they are flat over the parameter and their special fibres are the correspondences, as is needed to
lift the kernel sheaves of caps and cups.

## Main results

* `CautisKamnitzer.isEquivariantRelation_deformedCap`,
  `CautisKamnitzer.isEquivariantRelation_deformedCup`
* `CautisKamnitzer.deformedCapFamily_flat`, `CautisKamnitzer.deformedCupFamily_flat`
-/

noncomputable section

open DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram Submodule Algebra.TensorProduct

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N n j : ℕ}

/-- Base change keeps the deformed correspondence. -/
theorem InDeformedCap.map {A B : Type} [CommRing A] [CommRing B] {q : A}
    {M L : ℕ → Submodule A (Fin 2 × Fin N → A)} (h : InDeformedCap j n q M L) (f : A →+* B) :
    InDeformedCap j n (f q) (fun k => coordMap f (M k)) fun k => coordMap f (L k) :=
  ⟨fun k hk => ⟨coordMap_mono (h.1 k hk).1, coordMap_mono (h.1 k hk).2⟩,
    fun k hk hkn => by
      rw [← coordMap_map_capShift]
      exact coordMap_mono (h.2 k hk hkn)⟩

/-- Scaling keeps a containment of the image under a deformation of `z`. -/
theorem map_capShift_le_scale {A : Type} [CommRing A] {q : A}
    {P Q : Submodule A (Fin 2 × Fin N → A)} (h : P.map (capShift q) ≤ Q)
    {u : Fin 2 × Fin N → Aˣ} {x : Aˣ} (hu : IsShiftCompatible u x) :
    (P.map (scaleEquiv u).toLinearMap).map (capShift ((x : A) * q)) ≤
      Q.map (scaleEquiv u).toLinearMap := by
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  refine ⟨(x : A) • capShift q v, smul_mem _ _ (h ⟨v, hv, rfl⟩), ?_⟩
  rw [capShift_apply, capShift_apply, LinearEquiv.coe_coe, map_smul, map_sub, map_smul,
    shift_scaleEquiv hu, smul_sub, mul_smul]

/-- Scaling keeps the deformed correspondence. -/
theorem InDeformedCap.scale {A : Type} [CommRing A] {q : A}
    {M L : ℕ → Submodule A (Fin 2 × Fin N → A)} (h : InDeformedCap j n q M L)
    {u : Fin 2 × Fin N → Aˣ} {x : Aˣ} (hu : IsShiftCompatible u x) :
    InDeformedCap j n ((x : A) * q) (fun k => (M k).map (scaleEquiv u).toLinearMap)
      fun k => (L k).map (scaleEquiv u).toLinearMap :=
  ⟨fun k hk => ⟨map_mono (h.1 k hk).1, map_mono (h.1 k hk).2⟩,
    fun k hk hkn => map_capShift_le_scale (h.2 k hk hkn) hu⟩

variable (N n j) in
/-- The deformed cap is equivariant. -/
theorem isEquivariantRelation_deformedCap (a : ℂ) (hj : j ≤ n) :
    IsEquivariantRelation (N := N) n (n + 2) (deformedCapRelation N n j a) where
  map A B _ _ _ _ f e M L h := by
    have h' := InDeformedCap.map h f.toRingHom
    rwa [show f.toRingHom (algebraMap ℂ A a * e) = algebraMap ℂ B a * f e by simp] at h'
  scale A _ _ u x hu e M L h := by
    have h' := InDeformedCap.scale h hu
    rwa [mul_left_comm] at h'
  congr A _ _ e M M' L L' hM hL h := InDeformedCap.congr h hj hM hL

variable (N n j) in
/-- The deformed cup is equivariant. -/
theorem isEquivariantRelation_deformedCup (a : ℂ) (hj : j ≤ n) :
    IsEquivariantRelation (N := N) (n + 2) n (deformedCupRelation N n j a) where
  map A B _ _ _ _ f e M L h := (isEquivariantRelation_deformedCap N n j a hj).map A B f e L M h
  scale A _ _ u x hu e M L h :=
    (isEquivariantRelation_deformedCap N n j a hj).scale A u x hu e L M h
  congr A _ _ e M M' L L' hM hL h :=
    (isEquivariantRelation_deformedCap N n j a hj).congr A e L L' M M' hL hM h

variable (hn : n < N) (hn₂ : n + 2 < N) (hj : j ≤ n) (a : ℂ) (c : Fin n → ℂ)

/-- The correspondence of a cap is cut out by its ideals. -/
theorem forall_mem_capIdeal_iff {hn : n ≤ N} {hN : n + 2 ≤ N}
    (U : ChartSet n × ChartSet (n + 2)) {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : chartOverlap hn U.1 ⊗[ℂ] chartOverlap hN U.2 →ₐ[ℂ] A) :
    (∀ x ∈ locusIdeal hn hN (fun _ _ M L => CapRel j M L) U, φ x = 0) ↔
      CapRel j ((chartChain hn U.1).map (φ.comp includeLeft).toRingHom)
        ((chartChain hN U.2).map (φ.comp includeRight).toRingHom) :=
  forall_mem_locusIdeal_iff (fun _ _ _ _ _ _ hK hL => exists_ideal_capRel j hN hK hL) U φ

/-- The correspondence of a cup is cut out by its ideals. -/
theorem forall_mem_cupIdeal_iff {hn : n ≤ N} {hN : n + 2 ≤ N}
    (U : ChartSet (n + 2) × ChartSet n) {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : chartOverlap hN U.1 ⊗[ℂ] chartOverlap hn U.2 →ₐ[ℂ] A) :
    (∀ x ∈ locusIdeal hN hn (fun _ _ L M => CapRel j M L) U, φ x = 0) ↔
      CapRel j ((chartChain hn U.2).map (φ.comp includeRight).toRingHom)
        ((chartChain hN U.1).map (φ.comp includeLeft).toRingHom) :=
  forall_mem_locusIdeal_iff (fun _ _ _ _ _ _ hK hL => exists_ideal_capRel j hN hL hK) U φ

include hj in
/-- **The deformed correspondence of a cap is flat, and deforms the correspondence.** -/
theorem deformedCapFamily_flat (U : ChartSet n × ChartSet (n + 2)) :
    let J := deformedFamilyIdeal hn hn₂ c (capInsert j a c) (deformedCapRelation N n j a) U
    J.map (reduceBoth (chartOverlap hn.le U.1) (chartOverlap hn₂.le U.2)) =
        locusIdeal hn.le hn₂.le (fun _ _ M L => CapRel j M L) U ∧
      ∀ g, epsLeft _ _ * g ∈ J → g ∈ J ⊔ Ideal.span {epsLeft _ _} :=
  deformedCap_flat hn₂.le hj (isUniversalDeformed_chartDeformedChain hn c U.1)
    (fun _ hk => coordMap_fst_chartDeformedChain hn c U.1 hk)
    (U.1.2.image (wordFrame hn.le))
    (isUniversalDeformed_chartDeformedChain hn₂ (capInsert j a c) U.2)
    (fun _ hk => coordMap_fst_chartDeformedChain hn₂ (capInsert j a c) U.2 hk)
    (isUniversalFor_chartChain hn₂.le U.2).1 (stackFrame_chartWord_mem hn₂ U.2)
    fun _ _ _ χ => forall_mem_capIdeal_iff U χ

include hj in
/-- **The deformed correspondence of a cup is flat, and deforms the correspondence.** -/
theorem deformedCupFamily_flat (U : ChartSet (n + 2) × ChartSet n) :
    let J := deformedFamilyIdeal hn₂ hn (capInsert j a c) c (deformedCupRelation N n j a) U
    J.map (reduceBoth (chartOverlap hn₂.le U.1) (chartOverlap hn.le U.2)) =
        locusIdeal hn₂.le hn.le (fun _ _ L M => CapRel j M L) U ∧
      ∀ g, epsLeft _ _ * g ∈ J → g ∈ J ⊔ Ideal.span {epsLeft _ _} :=
  deformedCup_flat hn₂.le hj (isUniversalDeformed_chartDeformedChain hn c U.2)
    (fun _ hk => coordMap_fst_chartDeformedChain hn c U.2 hk)
    (U.2.2.image (wordFrame hn.le))
    (isUniversalDeformed_chartDeformedChain hn₂ (capInsert j a c) U.1)
    (fun _ hk => coordMap_fst_chartDeformedChain hn₂ (capInsert j a c) U.1 hk)
    (isUniversalFor_chartChain hn₂.le U.1).1 (stackFrame_chartWord_mem hn₂ U.1)
    fun _ _ _ χ => forall_mem_cupIdeal_iff U χ

end CautisKamnitzer

end
