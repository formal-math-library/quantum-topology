/-
Kernels and images of two cobordisms on Khovanov homology from those on labelled states.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.GaussianHomology
import Canon.Lasagna.SphereProduct.Proofs.CapCup.LabelledStates
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Kernel and image of two saddles

Let the formal value of a cobordism from a drawn link lose, on labelled states, only states with a
crossing `c`, and let that of a cobordism to the link with some components reversed be injective
with the states with `c` for image, both up to a factor.  Then a class of the drawn link that the
first cobordism kills has a non-zero multiple that comes, with the components reversed, through the
second one.

## Main results

* `StatementNotions.exists_khMap_eq_smul_flipIso`: the statement for integral homology.
* `StatementNotions.flipSum_mem_range`: the statement over a field of characteristic zero.
-/

noncomputable section

open CategoryTheory
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open TopologicalFour.BallSurfaces (labelMap LabelFamily)
open HomologicalComplex (homologyMap)
open ClarkMorrisonWalker (exists_iCycles_eq d_iCycles homologyπ_surjective homologyπ_eq_zero_iff
  iCycles_injective)
open Lasagna Lasagna.DrawnRecord
open scoped TensorProduct DirectSum

namespace StatementNotions.LabelledStates

/-! ### Cycles of complexes of abelian groups -/

section algebra

variable {K L : CochainComplex (ModuleCat.{0} ℤ) ℤ} (φ : K ⟶ L) {m r : ℤ}

theorem homologyMap_homologyπ (z : K.cycles r) : homologyMap φ r (K.homologyπ r z) =
    L.homologyπ r (HomologicalComplex.cyclesMap φ r z) :=
  congr($(HomologicalComplex.homologyπ_naturality φ r).hom z)

theorem iCycles_cyclesMap (z : K.cycles r) :
    L.iCycles r (HomologicalComplex.cyclesMap φ r z) = φ.f r (K.iCycles r z) :=
  congr($(HomologicalComplex.cyclesMap_i φ r).hom z)

theorem map_d {s : ℤ} (w : K.X s) : φ.f r (K.d s r w) = L.d s r (φ.f s w) :=
  congr($(φ.comm s r).hom w).symm

/-- A class that a map kills has a multiple that is the class of a cycle killed by the map, if the
map is onto in the degree below up to that multiple. -/
theorem exists_cycle_of_homologyMap_eq_zero
    (hφ : ∀ v : L.X (r - 1), ∃ w, φ.f (r - 1) w = m • v) {x : K.homology r}
    (hx : homologyMap φ r x = 0) :
    ∃ z : K.cycles r, K.homologyπ r z = m • x ∧ φ.f r (K.iCycles r z) = 0 := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective r x
  rw [homologyMap_homologyπ, homologyπ_eq_zero_iff] at hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨w, hw⟩ := hφ u
  refine ⟨m • z - K.toCycles (r - 1) r w, ?_, ?_⟩
  · have h : K.homologyπ r (K.toCycles (r - 1) r w) = 0 :=
      congr($(K.toCycles_comp_homologyπ (r - 1) r).hom w)
    rw [map_sub, map_zsmul, h, sub_zero]
  · have h : K.iCycles r (K.toCycles (r - 1) r w) = K.d (r - 1) r w :=
      congr($(K.toCycles_i (r - 1) r).hom w)
    rw [map_sub, map_zsmul, h, map_sub, map_zsmul, map_d, hw, map_zsmul, hu, iCycles_cyclesMap,
      sub_self]

/-- A multiple of the class of a cycle is in the image, if that multiple of its chain is and the
map is injective in the degree above. -/
theorem exists_homologyMap_eq_smul (hφ : ∀ w : K.X (r + 1), φ.f (r + 1) w = 0 → w = 0)
    {z : L.cycles r} (hz : ∃ w, φ.f r w = m • L.iCycles r z) :
    ∃ y, homologyMap φ r y = m • L.homologyπ r z := by
  obtain ⟨w, hw⟩ := hz
  obtain ⟨y, rfl⟩ := exists_iCycles_eq (K := K) (x := w)
    (hφ _ (by rw [map_d, hw, map_zsmul, d_iCycles, zsmul_zero]))
  refine ⟨K.homologyπ r y, ?_⟩
  rw [homologyMap_homologyπ, ← map_zsmul]
  exact congrArg _ (iCycles_injective r ((iCycles_cyclesMap φ y).trans (hw.trans
    (map_zsmul _ _ _).symm)))

end algebra

variable {so : StateOrders}

/-- The classes of the cycles on the states with a crossing, read on labellings. -/
theorem mem_classesOn_iff (X : DrawnRecord) (c : X.diagram.Crossing) (r : ℤ)
    (y : khTotal so X.diagram r) : y ∈ classesOn X.diagram (so X.diagram) c r ↔
      ∃ z : (labelComplex X).cycles r,
        (labelComplex X).homologyπ r z = (homologyIso so X r).hom y ∧
          ∀ B : DrawnLayer X.diagram r, c ∉ B.1 → (labelComplex X).iCycles r z B = 0 := by
  let K := BarNatan.tqftComplex (formalComplex so X)
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨HomologicalComplex.cyclesMap (chainsIso so X).hom r u,
      (homologyMap_homologyπ _ u).symm, ?_⟩
    have h := (mem_chainsOff_placesOff_iff X so c r (K.iCycles r u)).1 hu
    rw [iCycles_cyclesMap]
    exact h
  · rintro ⟨z, hz, h⟩
    refine ⟨HomologicalComplex.cyclesMap (chainsIso so X).inv r z, ?_, ?_⟩
    · refine (mem_chainsOff_placesOff_iff X so c r (K.iCycles r _)).2 ?_
      have e : (chainsIso so X).hom.f r (K.iCycles r (HomologicalComplex.cyclesMap
          (chainsIso so X).inv r z)) = (labelComplex X).iCycles r z :=
        (congrArg ((chainsIso so X).hom.f r) (iCycles_cyclesMap (chainsIso so X).inv z)).trans
          congr($(HomologicalComplex.congr_hom (chainsIso so X).inv_hom_id r).hom _)
      intro B hB
      exact (congrFun e B).trans (h B hB)
    · refine (homologyMap_homologyπ (chainsIso so X).inv z).symm.trans
        ((congrArg (homologyMap (chainsIso so X).inv r) hz).trans ?_)
      exact congr($((homologyIso so X r).hom_inv_id).hom y)

end StatementNotions.LabelledStates

namespace StatementNotions

open LabelledStates

variable {so : StateOrders} {X Y Z : DrawnRecord} {a : Fin X.frame.n → Bool}

/-- **Kernel and image of two saddles.**  A class killed by the first cobordism has a non-zero
multiple that comes, with the components reversed, through the second one. -/
theorem exists_khMap_eq_smul_flipIso {S₁ : Knot.LinkCobordism X.link Y.link}
    {S₂ : Knot.LinkCobordism Z.link (X.flipRecord a).link}
    {ψ₁ : drawnBracket X.frame.drawnDiagram ⟶ drawnBracket Y.frame.drawnDiagram}
    {ψ₂ : drawnBracket Z.frame.drawnDiagram ⟶ drawnBracket (X.flipRecord a).frame.drawnDiagram}
    (h₁ : S₁.toSlab.IsFormalValue X.frame.toDrawing Y.frame.toDrawing ((toKobUpToSign ℤ).map ψ₁))
    (h₂ : S₂.toSlab.IsFormalValue Z.frame.toDrawing (X.flipRecord a).frame.toDrawing
      ((toKobUpToSign ℤ).map ψ₂)) {m : ℤ} (hm : m ≠ 0) (c : Fin X.diagram.numCrossings)
    (hker₁ : ∀ r w, labelMap (ψ₁.f r) w = 0 →
      ∀ B : (Canon.VirtualTangleDiagram.ofLinkDiagram X.frame.drawnDiagram.diagram).Layer r,
        c ∉ B.1 → w B = 0)
    (hrange₁ : ∀ r (v : LabelFamily ((drawnBracket Y.frame.drawnDiagram).X r)),
      ∃ w, labelMap (ψ₁.f r) w = m • v)
    (hker₂ : ∀ r w, labelMap (ψ₂.f r) w = 0 → w = 0)
    (hrange₂ : ∀ r (v : LabelFamily ((drawnBracket (X.flipRecord a).frame.drawnDiagram).X r)),
      (∀ B : (Canon.VirtualTangleDiagram.ofLinkDiagram
        (X.flipRecord a).frame.drawnDiagram.diagram).Layer r, c ∉ B.1 → v B = 0) →
          ∃ w, labelMap (ψ₂.f r) w = m • v)
    (r r' : ℤ) (hr : X.flipShift a + r = r') (x : khTotal so X.diagram r')
    (hx : (khMap so X Y S₁ r').hom x = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ z, (khMap so Z (X.flipRecord a) S₂ r).hom z =
      n • (X.flipIso a so r r' hr).inv.hom x := by
  obtain ⟨σ₁, hσ₁⟩ := exists_khMap_eq (so := so) h₁
  obtain ⟨σ₂, hσ₂⟩ := exists_khMap_eq (so := so) (X := Z) (Y := X.flipRecord a) h₂
  let Λ := labelFunctor.mapHomologicalComplex (ComplexShape.up ℤ)
  have hx' : homologyMap (Λ.map ψ₁) r' ((homologyIso so X r').hom x) = 0 := by
    have h' : (homologyIso so Y r').hom ((khMap so X Y S₁ r').hom x) = 0 := by rw [hx, map_zero]
    have h'' : (σ₁ : ℤ) • homologyMap (Λ.map ψ₁) r' ((homologyIso so X r').hom x) = 0 :=
      (congr($(hσ₁ r').hom x)).symm.trans h'
    rcases Int.units_eq_one_or σ₁ with rfl | rfl <;> simpa using h''
  obtain ⟨z, hz, hz₀⟩ := exists_cycle_of_homologyMap_eq_zero (Λ.map ψ₁) (hrange₁ (r' - 1)) hx'
  have hmem : m • x ∈ classesOn X.diagram (so X.diagram) c r' :=
    (mem_classesOn_iff X c r' _).2 ⟨z, hz.trans (map_zsmul _ _ _).symm, hker₁ r' _ hz₀⟩
  rw [← map_flipHomologyIso_classesOn (X.flipOf a) (so (X.flipRecord a).diagram) (so X.diagram)
    (k := X.flipShift a) (add_sub_cancel _ _).symm r r' hr c] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  have hy' : y = m • (X.flipIso a so r r' hr).inv.hom x := by
    rw [← map_zsmul, ← hyx]
    exact congr($((X.flipIso a so r r' hr).hom_inv_id).hom y).symm
  obtain ⟨u, hu, hu'⟩ := (mem_classesOn_iff (X.flipRecord a) c r y).1 hy
  obtain ⟨v, hv⟩ := exists_homologyMap_eq_smul (Λ.map ψ₂) (hker₂ (r + 1)) (z := u)
    (hrange₂ r _ hu')
  refine ⟨σ₂ * (m * m), mul_ne_zero (Units.ne_zero σ₂) (mul_ne_zero hm hm),
    (homologyIso so Z r).inv v, ?_⟩
  have e : (homologyIso so (X.flipRecord a) r).hom
      ((khMap so Z (X.flipRecord a) S₂ r).hom ((homologyIso so Z r).inv v)) =
      (homologyIso so (X.flipRecord a) r).hom
        ((σ₂ * (m * m)) • (X.flipIso a so r r' hr).inv.hom x) := by
    have e₁ : homologyMap (Λ.map ψ₂) r ((homologyIso so Z r).hom ((homologyIso so Z r).inv v)) =
        m • (homologyIso so (X.flipRecord a) r).hom y :=
      (congrArg (homologyMap (Λ.map ψ₂) r) (congr($((homologyIso so Z r).inv_hom_id).hom v))).trans
        (hv.trans (congrArg (m • ·) hu))
    refine (congr($(hσ₂ r).hom ((homologyIso so Z r).inv v))).trans
      ((congrArg ((σ₂ : ℤ) • ·) e₁).trans ?_)
    rw [hy', map_zsmul, map_zsmul, smul_smul, smul_smul, mul_assoc]
  exact (ModuleCat.mono_iff_injective (homologyIso so (X.flipRecord a) r).hom).1 inferInstance e

/-- Multiples in the image of an integral map are in the image over a field of characteristic
zero. -/
theorem baseChange_mem_range {k M N P Q : Type*} [Field k] [CharZero k] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q] [Module ℤ M] [Module ℤ N] [Module ℤ P]
    [Module ℤ Q] {f : M →ₗ[ℤ] N} {g : M →ₗ[ℤ] P} {h : Q →ₗ[ℤ] P}
    (H : ∀ x, f x = 0 → ∃ n : ℤ, n ≠ 0 ∧ ∃ z, h z = n • g x) {v : k ⊗[ℤ] M}
    (hv : f.baseChange k v = 0) : g.baseChange k v ∈ LinearMap.range (h.baseChange k) := by
  have hv' : v ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor k k f) := hv
  rw [Module.Flat.ker_lTensor_eq] at hv'
  obtain ⟨w, rfl⟩ := hv'
  clear hv
  induction w with
  | zero => simp
  | add w w' h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
  | tmul c x =>
    obtain ⟨n, hn, z, hz⟩ := H x.1 x.2
    have hn' : (n : k) ≠ 0 := Int.cast_ne_zero.2 hn
    refine ⟨(c / n) ⊗ₜ z, ?_⟩
    rw [LinearMap.baseChange_tmul, hz]
    refine (map_zsmul (TensorProduct.mk ℤ k P (c / n)) n (g x)).trans ?_
    rw [← Int.cast_smul_eq_zsmul k, TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_div_cancel₀ _ hn']
    rfl

/-- **Kernel and image of two saddles over a field of characteristic zero**, all degrees
together. -/
theorem flipSum_mem_range {k : Type} [Field k] [CharZero k]
    {S₁ : Knot.LinkCobordism X.link Y.link} {S₂ : Knot.LinkCobordism Z.link (X.flipRecord a).link}
    (H : ∀ r r' (hr : X.flipShift a + r = r') (x : khTotal so X.diagram r'),
      (khMap so X Y S₁ r').hom x = 0 → ∃ n : ℤ, n ≠ 0 ∧ ∃ z,
        (khMap so Z (X.flipRecord a) S₂ r).hom z = n • (X.flipIso a so r r' hr).inv.hom x)
    {v : ⨁ h, k ⊗[ℤ] khTotal so X.diagram h}
    (hv : DirectSum.lmap (fun h => (khMap so X Y S₁ h).hom.baseChange k) v = 0) :
    X.flipSum a so k v ∈ LinearMap.range
      (DirectSum.lmap fun h => (khMap so Z (X.flipRecord a) S₂ h).hom.baseChange k) := by
  classical
  rw [← DirectSum.sum_support_of v, map_sum]
  refine sum_mem fun h _ => ?_
  have hh : (khMap so X Y S₁ h).hom.baseChange k (v h) = 0 := congr($hv h)
  obtain ⟨w, hw⟩ := baseChange_mem_range (H (h + -X.flipShift a) h (by omega)) hh
  refine ⟨DirectSum.lof k ℤ _ (h + -X.flipShift a) w, ?_⟩
  rw [DirectSum.lmap_lof, hw, ← DirectSum.lof_eq_of k, flipSum, DirectSum.toModule_lof]
  rfl

end StatementNotions
