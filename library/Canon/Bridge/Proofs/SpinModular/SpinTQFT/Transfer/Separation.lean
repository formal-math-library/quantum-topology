/-
Spin structures are separated by embedded curves.
-/
import Canon.Lemmas.Covering.TransportTube
import Canon.Lemmas.FundamentalGroup.FibreLoop
import Canon.Lemmas.Skein.RealiseCurves
import Canon.Lemmas.SpinTQFT.Rigid.Descent
import Canon.Lemmas.SpinTQFT.Rigid.MatrixSign
import Canon.Lemmas.SpinTQFT.Rigid.Relative
import Canon.Lemmas.SpinTQFT.Rigid.SeamFrames

/-!
# Spin structures are separated by embedded curves

The product of two rigid spin structures is one on the turns in a fibre, so on loops of frames it
is a transport of the loop below.  Structures with one value on all loops differ by marks.  So
finitely many structures on a three-manifold are separated by finitely many disjoint embedded
curves: two that are not isomorphic have different values on every loop of frames over a curve
freely homotopic to one of them.

## Main results

* `Manifold.RigidSpinStructure.exists_baseTransport`
* `Manifold.RigidSpinStructure.exists_eq_gauge_of_forall_loop`
* `Manifold.RigidSpinStructure.exists_hasCores_separating`
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace Manifold.RigidSpinStructure

open OrientedFrameBundle

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- On loops the product of two structures is a transport of the loops below. -/
theorem exists_baseTransport [FiniteDimensional ℝ E] (hE : 0 < finrank ℝ E)
    (q q' : RigidSpinStructure o) :
    ∃ ρ : PathTransport M ℤˣ, ∀ (z : OrientedFrameBundle o) (ℓ : Path z z),
      q.toFun ℓ * q'.toFun ℓ = ρ.toFun (ℓ.map (proj (o := o)).continuous) := by
  have hfib : ∀ (z : OrientedFrameBundle o) (ℓ : Path z z), (∀ t, proj (ℓ t) = proj z) →
      (q.transport.mul q'.transport).toFun ℓ = 1 := by
    intro z ℓ hℓ
    let v : C({p : OrientedFrameBundle o // proj p ∈ (univ : Set M)}, OrientedFrameBundle o) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    have e := PathTransport.eq_of_forall_proj_eq (q.transport.comap v) (q'.transport.comap v)
      (fun p hp i j hij => ((q.transport.toFun_congr _ _ fun _ => rfl).trans
        (q.map_rotationLoop p i j hij)).trans ((q'.transport.toFun_congr _ _ fun _ => rfl).trans
          (q'.map_rotationLoop p i j hij)).symm)
      (ℓ.subtypeMk fun _ => mem_univ _) hℓ
    have e' : q.transport.toFun ℓ = q'.transport.toFun ℓ :=
      ((q.transport.toFun_congr _ _ fun _ => rfl).trans e).trans
        (q'.transport.toFun_congr _ _ fun _ => rfl)
    rw [PathTransport.mul_toFun, e', Int.units_mul_self]
  obtain ⟨ρ, u, -, h⟩ := (q.transport.mul q'.transport).exists_descend (proj (o := o))
    (exists_isOpen_transport o)
    (fun x => exists_proj_eq o hE x)
    (fun z z' hz => exists_path_forall_proj_eq z z' hz) hfib (A := ∅) (injOn_empty _)
  refine ⟨ρ, fun z ℓ => ?_⟩
  have := congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun ℓ) h
  simp only [PathTransport.mul_toFun, transport_toFun, PathTransport.gauge_toFun] at this
  rw [this, mul_comm _ (u z), mul_inv_cancel_left]
  rfl

/-- Structures with one value on every loop differ by a change of marks. -/
theorem exists_eq_gauge_of_forall_loop (q q' : RigidSpinStructure o)
    (h : ∀ (z : OrientedFrameBundle o) (ℓ : Path z z), q.toFun ℓ = q'.toFun ℓ) :
    ∃ k, q' = q.gauge k := by
  classical
  let r : OrientedFrameBundle o → OrientedFrameBundle o := fun z =>
    (Quotient.mk (pathSetoid (OrientedFrameBundle o)) z).out
  have hr : ∀ z, Joined (r z) z := fun z => Quotient.mk_out (s := pathSetoid _) z
  refine ⟨fun z => (q.toFun (hr z).somePath)⁻¹ * q'.toFun (hr z).somePath,
    transport_injective (PathTransport.ext' fun {a b} γ => ?_)⟩
  have hab : r a = r b := congrArg Quotient.out (Quotient.sound (s := pathSetoid _) ⟨γ⟩)
  let P : Path (r a) a := (hr a).somePath
  let Q : Path (r a) b := (hr b).somePath.cast hab rfl
  have hQ : ∀ p : RigidSpinStructure o, p.toFun (hr b).somePath = p.toFun Q := fun p =>
    p.transport.toFun_congr _ _ fun _ => rfl
  have e := h _ ((P.trans γ).trans Q.symm)
  simp only [← transport_toFun, PathTransport.map_trans, PathTransport.toFun_symm] at e hQ
  rw [transport_gauge, PathTransport.gauge_toFun]
  simp only [← transport_toFun, hQ]
  calc q'.transport.toFun γ = (q'.transport.toFun P)⁻¹ *
        (q'.transport.toFun P * q'.transport.toFun γ * (q'.transport.toFun Q)⁻¹) *
        q'.transport.toFun Q := by group
    _ = (q'.transport.toFun P)⁻¹ *
        (q.transport.toFun P * q.transport.toFun γ * (q.transport.toFun Q)⁻¹) *
        q'.transport.toFun Q := by rw [e]
    _ = _ := by simp only [Int.units_inv_eq_self]; ac_rfl

/-- **Finitely many structures are separated by disjoint embedded curves.** -/
theorem exists_hasCores_separating [T2Space M] [IsManifold I ∞ M] (hE : finrank ℝ E = 3)
    {ι : Type*} [Finite ι] (F : ι → RigidSpinStructure o) :
    ∃ (n : ℕ) (L : Skein.FramedLink I M) (c : Fin n → C(Circle, M)), L.HasCores c ∧
      ∀ i j, (∀ k, F j ≠ (F i).gauge k) → ∃ a, ∀ ℓ : C(Circle, OrientedFrameBundle o),
        ((proj (o := o)).comp ℓ).Homotopic (c a) →
          (F i).toFun (FundamentalGroup.circleLoop ℓ) ≠
            (F j).toFun (FundamentalGroup.circleLoop ℓ) := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let P := {p : ι × ι // ∀ k, F p.2 ≠ (F p.1).gauge k}
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  have hloop : ∀ p : P, ∃ γ : C(Circle, M), ∀ ℓ : C(Circle, OrientedFrameBundle o),
      ((proj (o := o)).comp ℓ).Homotopic γ →
        (F p.1.1).toFun (FundamentalGroup.circleLoop ℓ) ≠
          (F p.1.2).toFun (FundamentalGroup.circleLoop ℓ) := by
    rintro ⟨⟨i, j⟩, hij⟩
    obtain ⟨ρ, hρ⟩ := exists_baseTransport (by omega) (F i) (F j)
    obtain ⟨z, p, hp⟩ : ∃ z, ∃ p : Path z z, (F i).toFun p ≠ (F j).toFun p := by
      by_contra! h
      obtain ⟨k, hk⟩ := exists_eq_gauge_of_forall_loop (F i) (F j) h
      exact hij k hk
    obtain ⟨c₀, hc₀⟩ := FundamentalGroup.exists_circleMap (p.map (proj (o := o)).continuous)
    have hρc : ρ.toFun (FundamentalGroup.circleLoop c₀) ≠ 1 := fun h1 => hp <| by
      rw [ρ.toFun_congr (FundamentalGroup.circleLoop c₀) (p.map (proj (o := o)).continuous) hc₀,
        ← hρ] at h1
      rw [mul_eq_one_iff_eq_inv.1 h1, Int.units_inv_eq_self]
    refine ⟨c₀, fun ℓ ⟨G⟩ heq => hρc ?_⟩
    rw [← PathTransport.toFun_circleLoop_eq_of_homotopic ρ G,
      ρ.toFun_congr (FundamentalGroup.circleLoop ((proj (o := o)).comp ℓ))
        ((FundamentalGroup.circleLoop ℓ).map (proj (o := o)).continuous) fun _ => rfl,
      ← hρ, heq, Int.units_mul_self]
  choose γ hγ using hloop
  obtain ⟨L, c, hL, hc⟩ := Skein.Homotopy.exists_hasCores_homotopic (I := I) hE
    (fun a => γ (e.symm a))
  refine ⟨n, L, c, hL, fun i j h => ⟨e ⟨(i, j), h⟩, fun ℓ hℓ => hγ ⟨(i, j), h⟩ ℓ ?_⟩⟩
  simpa using hℓ.trans (hc _)

end Manifold.RigidSpinStructure

end
