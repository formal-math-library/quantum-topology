import Canon.ClassicalLanglands.AssociatedBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedPairingTensor

/-!
# Invariant pairings of associated bundles

An invariant bilinear form `B` of representations `V'` and `V` pairs an equivariant section of
`V'` with one of `V` to an invariant function on `P`. If invariant functions on `P` come uniquely
from `Y`, as for a torsor, this is a function on `Y`, and where the associated bundle of `V` has
a frame the pairing is perfect as soon as `B` is.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands.SquareRoot

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
variable {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

lemma evalCoact_eq (V : FDComod.{u, u} k H) (U : Y.Opens) (v : V) :
    evalCoact f π V U v =
      (groupMap f π U).toLinearMap.rTensor V (TensorProduct.comm k V H (V.coact v)) := by
  simp only [evalCoact, LinearMap.comp_apply]
  induction V.coact v using TensorProduct.induction_on with
  | zero => simp
  | tmul w b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

lemma pairTensor_constTwist (U : Y.Opens) (s' : totalSections f π U ⊗[k] V')
    (s : totalSections f π U ⊗[k] V) :
    pairTensor B (productSections (H := H) f π U) (constTwist f π V' U s')
        (constTwist f π V U s) = projMap f π U (pairTensor B _ s' s) :=
  pairTensor_rTensor B (projMap f π U) s' s

include hB in
lemma pairTensor_actTwist (U : Y.Opens) (s' : totalSections f π U ⊗[k] V')
    (s : totalSections f π U ⊗[k] V) :
    pairTensor B (productSections (H := H) f π U) (actTwist f π α hα V' U s')
        (actTwist f π α hα V U s) = actMap f π α hα U (pairTensor B _ s' s) := by
  induction s' using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a v' =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b v =>
      simp only [actTwist_tmul, map_smul, LinearMap.smul_apply, evalCoact_eq, pairTensor_rTensor,
        hB, pairTensor_tmul, map_mul, AlgHom.commutes, smul_eq_mul]
      ring

include hB in
/-- The pairing of two equivariant sections is an invariant function. -/
theorem projMap_pairTensor (U : Y.Opens) (s' : equivariantSections f π α hα V' U)
    (s : equivariantSections f π α hα V U) :
    projMap (H := H) f π U (pairTensor B _ s'.1 s.1) =
      actMap f π α hα U (pairTensor B _ s'.1 s.1) := by
  rw [← pairTensor_constTwist, ← pairTensor_actTwist f π α hα B hB, s'.2, s.2]

/-- A function on the base as a function on `P`. -/
abbrev toTotal (U : Y.Opens) : Γ(Y, U) →+* totalSections f π U :=
  (π.app U).hom

lemma totalRes_toTotal {U U' : Y.Opens} (h : U' ≤ U) (r : Γ(Y, U)) :
    totalRes f π h (toTotal f π U r) = toTotal f π U' ((Y.presheaf.map (homOfLE h).op).hom r) :=
  totalRes_app f π h r

lemma actMap_toTotal (U : Y.Opens) (r : Γ(Y, U)) :
    actMap f π α hα U (toTotal f π U r) = projMap (H := H) f π U (toTotal f π U r) :=
  actMap_app f π α hα U r

lemma coe_sum_smul {W : FDComod.{u, u} k H} (U : Y.Opens) {ι : Type} [Fintype ι]
    (c : ι → Γ(Y, U)) (e : ι → equivariantSections f π α hα W U) :
    (∑ i, c i • e i : equivariantSections f π α hα W U).1 =
      ∑ i, toTotal f π U (c i) • (e i).1 := by
  rw [Submodule.coe_sum]
  rfl

lemma coords_fixed {ι : Type} [Fintype ι] {W : FDComod.{u, u} k H} (U : Y.Opens)
    {e : ι → equivariantSections f π α hα W U}
    (hli : LinearIndependent (productSections (H := H) f π U)
      fun i => constTwist f π W U (e i).1)
    (a : ι → totalSections f π U) (s : equivariantSections f π α hα W U)
    (ha : ∑ i, a i • (e i).1 = s.1) (i : ι) :
    projMap (H := H) f π U (a i) = actMap f π α hα U (a i) := by
  have h1 : constTwist f π W U s.1 =
      ∑ j, projMap (H := H) f π U (a j) • constTwist f π W U (e j).1 := by
    rw [← ha, map_sum]
    exact Finset.sum_congr rfl fun j _ => constTwist_smul f π W U _ _
  have h2 : actTwist f π α hα W U s.1 =
      ∑ j, actMap f π α hα U (a j) • constTwist f π W U (e j).1 := by
    rw [← ha, map_sum]
    refine Finset.sum_congr rfl fun j _ => (actTwist_smul f π α hα W U _ _).trans ?_
    exact congrArg _ (e j).2.symm
  exact Fintype.linearIndependent_iffₛ.1 hli _ _ ((h1.symm.trans s.2).trans h2) i

variable (hfix : ∀ (U : Y.Opens) (a : totalSections f π U),
  projMap (H := H) f π U a = actMap f π α hα U a → ∃! r : Γ(Y, U), toTotal f π U r = a)

include hfix in
lemma app_injective (U : Y.Opens) : Function.Injective (toTotal f π U) := fun _ r' h =>
  (hfix U _ (actMap_app f π α hα U r').symm).unique h rfl

/-- The pairing of equivariant sections, as functions on the base. -/
def sectionPairing (U : Y.Opens) :
    equivariantSections f π α hα V' U →ₗ[Γ(Y, U)]
      equivariantSections f π α hα V U →ₗ[Γ(Y, U)] Γ(Y, U) :=
  LinearMap.mk₂ _ (fun s' s => (hfix U _ (projMap_pairTensor f π α hα B hB U s' s)).choose)
    (fun a b c => app_injective f π α hα hfix U <| by
      simp only [map_add, (hfix U _ (projMap_pairTensor f π α hα B hB U _ _)).choose_spec.1]
      exact LinearMap.map_add₂ (pairTensor B _) a.1 b.1 c.1)
    (fun r a c => app_injective f π α hα hfix U <| by
      simp only [smul_eq_mul, map_mul,
        (hfix U _ (projMap_pairTensor f π α hα B hB U _ _)).choose_spec.1]
      exact LinearMap.map_smul₂ (pairTensor B _) (toTotal f π U r) a.1 c.1)
    (fun a b c => app_injective f π α hα hfix U <| by
      simp only [map_add, (hfix U _ (projMap_pairTensor f π α hα B hB U _ _)).choose_spec.1]
      exact (pairTensor B _ a.1).map_add b.1 c.1)
    (fun r a c => app_injective f π α hα hfix U <| by
      simp only [smul_eq_mul, map_mul,
        (hfix U _ (projMap_pairTensor f π α hα B hB U _ _)).choose_spec.1]
      exact (pairTensor B _ a.1).map_smul (toTotal f π U r) c.1)

/-- The pairing of sections pulls back to the pairing of functions on `P`. -/
theorem app_sectionPairing (U : Y.Opens) (s' : equivariantSections f π α hα V' U)
    (s : equivariantSections f π α hα V U) :
    toTotal f π U (sectionPairing f π α hα B hB hfix U s' s) =
      pairTensor B (totalSections f π U) s'.1 s.1 :=
  (hfix U _ (projMap_pairTensor f π α hα B hB U s' s)).choose_spec.1

/-- The pairing of sections commutes with restriction. -/
theorem res_sectionPairing {U U' : Y.Opens} (h : U' ≤ U)
    (s' : equivariantSections f π α hα V' U) (s : equivariantSections f π α hα V U) :
    (Y.presheaf.map (homOfLE h).op).hom (sectionPairing f π α hα B hB hfix U s' s) =
      sectionPairing f π α hα B hB hfix U' (equivariantRes f π α hα V' h s')
        (equivariantRes f π α hα V h s) := by
  refine app_injective f π α hα hfix U' ?_
  rw [app_sectionPairing, ← totalRes_toTotal, app_sectionPairing]
  exact (pairTensor_rTensor B (totalRes f π h) s'.1 s.1).symm

variable {U : Y.Opens} {e : Fin (Module.finrank k V) → equivariantSections f π α hα V U}
  (he : Submodule.span (totalSections f π U) (Set.range fun i => (e i).1) = ⊤)

include he in
/-- A frame of the associated bundle restricts to one. -/
theorem span_equivariantRes {U' : Y.Opens} (h : U' ≤ U) :
    Submodule.span (totalSections f π U')
      (Set.range fun i => (equivariantRes f π α hα V h (e i)).1) = ⊤ :=
  span_rTensor_eq_top (totalRes f π h) he

include he hfix in
/-- A frame is linearly independent over the functions on the base. -/
theorem linearIndependent_frame : LinearIndependent Γ(Y, U) e := by
  rw [Fintype.linearIndependent_iffₛ]
  intro c d hcd i
  refine app_injective f π α hα hfix U ?_
  exact Fintype.linearIndependent_iffₛ.1 (linearIndependent_of_span_eq_top he)
    (fun i => toTotal f π U (c i)) (fun i => toTotal f π U (d i))
    ((coe_sum_smul f π α hα U c e).symm.trans
      ((congrArg Subtype.val hcd).trans (coe_sum_smul f π α hα U d e))) i

include he hfix in
/-- A frame is a basis of the equivariant sections. -/
theorem exists_basis_of_frame :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) Γ(Y, U) (equivariantSections f π α hα V U),
      ⇑b = e := by
  refine ⟨Module.Basis.mk (v := e) (linearIndependent_frame f π α hα hfix he) ?_,
    Module.Basis.coe_mk _ _⟩
  rintro s -
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (he ▸ Submodule.mem_top : s.1 ∈ Submodule.span (totalSections f π U)
      (Set.range fun i => (e i).1))
  choose r hr using fun i => (hfix U (a i) (coords_fixed f π α hα U
    (linearIndependent_of_span_eq_top (span_rTensor_eq_top (projMap (H := H) f π U) he))
    a s ha i)).exists
  refine (Submodule.mem_span_range_iff_exists_fun _).2
    ⟨r, Subtype.ext ((coe_sum_smul f π α hα U r e).trans ?_)⟩
  simp only [hr, ha]

include he in
/-- Where there is a frame, the pairing of a perfect form is perfect. -/
theorem bijective_sectionPairing (hperf : Function.Bijective B) :
    Function.Bijective (sectionPairing f π α hα B hB hfix U) := by
  obtain ⟨b, hb⟩ := exists_basis_of_frame f π α hα hfix he
  let c := Module.Basis.mk (linearIndependent_of_span_eq_top he) he.ge
  have hc : ∀ i, c i = (e i).1 := fun i => Module.Basis.mk_apply _ _ i
  refine ⟨(injective_iff_map_eq_zero _).2 fun s' hs' => Subtype.ext ?_, fun φ => ?_⟩
  · refine (bijective_pairTensor (totalSections f π U) hperf).1 ?_
    rw [ZeroMemClass.coe_zero, map_zero]
    refine c.ext fun i => ?_
    rw [hc, ← app_sectionPairing f π α hα B hB hfix U s' (e i), hs']
    exact map_zero _
  · obtain ⟨x, hx⟩ := (bijective_pairTensor (totalSections f π U) hperf).2
      (c.constr (totalSections f π U) fun i => toTotal f π U (φ (e i)))
    have hx' : ∀ i, pairTensor B _ x (e i).1 = toTotal f π U (φ (e i)) := fun i => by
      rw [hx, ← hc, Module.Basis.constr_basis]
    have hmem : constTwist (H := H) f π V' U x = actTwist f π α hα V' U x := by
      refine (bijective_pairTensor (productSections (H := H) f π U) hperf).1 ?_
      refine LinearMap.ext_on_range (span_rTensor_eq_top (projMap (H := H) f π U) he) fun i => ?_
      change pairTensor B _ _ (constTwist f π V U (e i).1) =
        pairTensor B _ _ (constTwist f π V U (e i).1)
      conv_rhs => rw [(e i).2, pairTensor_actTwist f π α hα B hB, hx', actMap_toTotal]
      rw [pairTensor_constTwist, hx']
    refine ⟨⟨x, hmem⟩, b.ext fun i => app_injective f π α hα hfix U ?_⟩
    rw [app_sectionPairing, hb]
    exact hx' i

end ClassicalLanglands.SquareRoot
