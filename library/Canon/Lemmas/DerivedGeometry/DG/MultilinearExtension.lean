import Canon.DerivedGeometry.DG.MultilinearMap

/-!
# Multilinear maps of dg modules are multilinear maps

A multilinear map of dg modules is given on homogeneous elements. It extends in one way to a
multilinear map of the underlying groups, in the sense of Mathlib.

## Main result

* `DerivedGeometry.MultilinearMap.exists_equiv_multilinearMap`: the multilinear maps of dg modules
  are the multilinear maps of degree zero that obey the Koszul rule for scalars and differentials.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

/-- A dg module is the direct sum of its pieces. -/
theorem DGModule.exists_linearEquiv_deg (M : DGModule A) :
    ∃ E : M.carrier ≃ₗ[ℤ] Π₀ n, M.deg n, ∀ n (u : M.deg n), E u = DFinsupp.single n u := by
  classical
  let e := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom M.deg) M.isInternal
  refine ⟨{ e.symm with map_smul' := fun c x => _root_.map_zsmul e.symm c x }, fun n u => ?_⟩
  exact e.symm_apply_eq.2 (DirectSum.coeAddMonoidHom_of M.deg n u).symm

namespace MultilinearMap

variable {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A} {S : Finset (Fin p)} {N : DGModule B}

/-- A tuple with given members at the positions of `S`. -/
theorem exists_homog (d : S → ℤ) (v : ∀ a : S, (M a).deg (d a)) :
    ∃ x : ∀ a, (M a).Homog, ∀ a : S, x a = ⟨d a, v a, (v a).2⟩ := by
  classical
  exact ⟨fun a => if ha : a ∈ S then ⟨d ⟨a, ha⟩, v ⟨a, ha⟩, (v ⟨a, ha⟩).2⟩ else ⟨0, 0, zero_mem _⟩,
    fun a => dif_pos a.2⟩

/-- Multilinear maps with the same values on homogeneous elements are equal. -/
theorem ext_homog {F G : _root_.MultilinearMap ℤ (fun a : S => (M a).carrier) N.carrier}
    (h : ∀ x : ∀ a, (M a).Homog, F (fun a => (x a).val) = G fun a => (x a).val) : F = G := by
  classical
  choose E hE using fun a : S => (M a).exists_linearEquiv_deg
  have hE' : ∀ a n (u : (M a.1).deg n), (E a).symm (DFinsupp.single n u) = u :=
    fun a n u => (E a).symm_apply_eq.2 (hE a n u).symm
  have key : F.compLinearMap (fun a => (E a).symm.toLinearMap) =
      G.compLinearMap fun a => (E a).symm.toLinearMap :=
    _root_.MultilinearMap.dfinsupp_ext fun d => _root_.MultilinearMap.ext fun v => by
      obtain ⟨x, hx⟩ := exists_homog d v
      simpa [hE', hx] using h x
  refine _root_.MultilinearMap.ext fun v => ?_
  simpa using congrArg (fun H => H fun a => E a (v a)) key

/-- **Multilinear maps of dg modules extend to the underlying groups.** -/
theorem exists_extension (f : MultilinearMap φ M S N) :
    ∃ F : _root_.MultilinearMap ℤ (fun a : S => (M a).carrier) N.carrier,
      ∀ x : ∀ a, (M a).Homog, F (fun a => (x a).val) = f.toFun x := by
  classical
  choose E hE using fun a : S => (M a).exists_linearEquiv_deg
  choose y hy using fun d v => exists_homog (M := M) (S := S) d v
  have hslot : ∀ [DecidableEq S] (d : S → ℤ) (v : ∀ a : S, (M a).deg (d a)) (a : S)
      (u : (M a).deg (d a)),
      f.toFun (y d (Function.update v a u)) = f.inSlot a.2 (y d v) (d a) u := fun d v a u => by
    refine f.congr' fun b hb => ?_
    rw [hy d _ ⟨b, hb⟩]
    rcases eq_or_ne b a with rfl | hba
    · simp
    · have : (⟨b, hb⟩ : S) ≠ a := fun h => hba (congrArg Subtype.val h)
      simp [DGModule.slot, hba, hy d v ⟨b, hb⟩, this]
  let g : ∀ d : S → ℤ, _root_.MultilinearMap ℤ (fun a : S => (M a).deg (d a)) N.carrier := fun d =>
    { toFun := fun v => f.toFun (y d v)
      map_update_add' := fun v a u w => by
        rw [hslot, hslot, hslot, map_add]
      map_update_smul' := fun v a c u => by
        rw [hslot, hslot, _root_.map_zsmul] }
  refine ⟨(_root_.MultilinearMap.fromDFinsuppEquiv (fun _ : S => ℤ) ℤ g).compLinearMap
    fun a => (E a).toLinearMap, fun x => ?_⟩
  have hx : (fun a : S => (E a) (x a).val) = fun a : S =>
      DFinsupp.single (x a).degree (⟨(x a).val, (x a).mem⟩ : (M a).deg (x a).degree) :=
    funext fun a => hE a _ ⟨(x a).val, (x a).mem⟩
  refine (congrArg _ hx).trans ((_root_.MultilinearMap.fromDFinsuppEquiv_single (R := ℤ)
    (κ := fun _ : S => ℤ) (M := fun (a : S) n => (M a).deg n) g (fun a => (x a).degree)
      fun a => ⟨(x a).val, (x a).mem⟩).trans ?_)
  exact f.congr' fun a ha => hy _ _ ⟨a, ha⟩

/-- **The multilinear maps of dg modules are multilinear maps**: they are the multilinear maps `F`
of the underlying groups that have degree zero, take a scalar of degree `m` out of the input at `a`
with the sign `(-1)^{m (|x_b|, b < a)}`, and commute with the differentials, which reach the input
at `a` with the sign `(-1)^{(|x_b|, b < a)}`. -/
theorem exists_equiv_multilinearMap :
    ∃ e : MultilinearMap φ M S N ≃
        {F : _root_.MultilinearMap ℤ (fun a : S => (M a).carrier) N.carrier //
          ∀ x : ∀ a, (M a).Homog,
            F (fun a => (x a).val) ∈ N.deg (∑ a ∈ S, (x a).degree) ∧
            (∀ (a : S) (m : ℤ), ∀ r ∈ A.deg m,
              F (Function.update (fun b => (x b).val) a (r • (x a).val)) =
                ((m * before S a fun b => (x b).degree).negOnePow : ℤ) •
                  φ.toAlgHom r • F fun a => (x a).val) ∧
            N.d (F fun a => (x a).val) = ∑ a : S,
              ((before S a fun b => (x b).degree).negOnePow : ℤ) •
                F (Function.update (fun b => (x b).val) a ((M a).d (x a).val))},
      ∀ f x, (e f).1 (fun a => (x a).val) = f.toFun x := by
  classical
  have hup : ∀ (x : ∀ a, (M a).Homog) (a : S) (z : (M a).Homog),
      (fun b : S => (DGModule.slot x a z b).val) =
        Function.update (fun b : S => (x b).val) a z.val := fun x a z => funext fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simp
    · have : (b : Fin p) ≠ a := fun h => hb (Subtype.ext h)
      simp [DGModule.slot, hb, this]
  choose F hF using fun f : MultilinearMap φ M S N => exists_extension f
  refine ⟨⟨fun f => ⟨F f, fun x => ⟨?_, fun a m r hr => ?_, ?_⟩⟩, fun F =>
    ⟨fun x => F.1 fun a => (x a).val, fun x => (F.2 x).1, fun h => ?_,
      fun {a} ha x {n} u v hu hv => ?_, fun {a} ha x {e} r hr => ?_, fun x => ?_⟩,
    fun f => MultilinearMap.ext (hF f), fun F => Subtype.ext (ext_homog (hF _))⟩, fun f x => hF f x⟩
  · exact (hF f x).symm ▸ f.mem' x
  · have h := f.map_smul' a.2 x r hr
    rwa [← hF, ← hF, hup x a] at h
  · have h := f.d_apply' x
    rw [← Finset.sum_coe_sort S, ← hF] at h
    refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [← hF, hup x a]
    rfl
  · exact congrArg F.1 (funext fun a => by rw [h a a.2])
  · rw [hup x ⟨a, ha⟩, hup x ⟨a, ha⟩, hup x ⟨a, ha⟩]
    exact F.1.map_update_add (fun b : S => (x b).val) ⟨a, ha⟩ u v
  · rw [hup x ⟨a, ha⟩]
    exact (F.2 x).2.1 ⟨a, ha⟩ e r hr
  · rw [← Finset.sum_coe_sort S]
    refine (F.2 x).2.2.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [hup x a]
    rfl

end MultilinearMap

end DerivedGeometry
