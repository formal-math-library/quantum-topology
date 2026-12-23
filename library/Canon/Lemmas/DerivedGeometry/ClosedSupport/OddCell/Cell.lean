import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellBaseChange
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Instances
import Canon.Lemmas.DerivedGeometry.DGHom.AdjoinOdd

/-!
# A cell of degree one is an odd cell

Attaching one cell of degree one to a commutative dg algebra over a `ℚ`-algebra along a cycle `f`
of degree zero gives an odd cell: the extension is `B[e]`, with `e² = 0` and `d e = f`.

* `DerivedGeometry.oneCell`: the extension.
* `DerivedGeometry.oneCell_isOddCell`: it is an odd cell.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

open OddExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} {f : B.obj.carrier}
  (hf : f ∈ B.obj.deg 0) (hdf : B.obj.d f = 0)

/-- One cell of degree one attached along a cycle of degree zero. -/
noncomputable abbrev oneCell : CellExtension B :=
  CellExtension.ofCycles B (fun _ : PUnit.{u + 1} => 1) (fun _ => f)
    (fun _ => by simpa using hf) (fun _ => hdf)

/-- The cell. -/
noncomputable abbrev oneCellGen : (oneCell hf hdf).total.obj.carrier :=
  (oneCell hf hdf).gen PUnit.unit

theorem oneCellGen_mem : oneCellGen hf hdf ∈ (oneCell hf hdf).total.obj.deg 1 := by
  simpa using (oneCell hf hdf).gen_mem PUnit.unit

theorem d_oneCellGen :
    (oneCell hf hdf).total.obj.d (oneCellGen hf hdf) = (oneCell hf hdf).incl.hom.toAlgHom f :=
  CellExtension.ofCycles_d_gen (B := B) (fun _ : PUnit.{u + 1} => 1) (fun _ => f)
    (fun _ => by simpa using hf) (fun _ => hdf) PUnit.unit

theorem oneCellGen_mul_self : oneCellGen hf hdf * oneCellGen hf hdf = 0 :=
  mul_self_eq_zero_of_odd (a := 1) odd_one (oneCellGen_mem hf hdf)

/-- An element of the extension from its two coefficients. -/
noncomputable def oneCellCombine :
    OddExtension B.obj →ₗ[k] (oneCell hf hdf).total.obj.carrier :=
  ((oneCell hf hdf).incl.hom.toAlgHom.toLinearMap.coprod
    (LinearMap.mulLeft k (oneCellGen hf hdf) ∘ₗ (oneCell hf hdf).incl.hom.toAlgHom.toLinearMap)) ∘ₗ
      prodEquiv.toLinearMap

theorem oneCellCombine_apply (x : OddExtension B.obj) :
    oneCellCombine hf hdf x = (oneCell hf hdf).incl.hom.toAlgHom x.fst +
      oneCellGen hf hdf * (oneCell hf hdf).incl.hom.toAlgHom x.snd :=
  rfl

theorem incl_mul_oneCellGen (a : B.obj.carrier) :
    (oneCell hf hdf).incl.hom.toAlgHom a * oneCellGen hf hdf =
      oneCellGen hf hdf * (oneCell hf hdf).incl.hom.toAlgHom (Twist.twist B.obj a) := by
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
  | @homogeneous m x =>
    rw [Twist.twist_apply x.2, map_zsmul, mul_smul_comm,
      (oneCell hf hdf).total.property ((oneCell hf hdf).incl.hom.map_mem x.2)
        (oneCellGen_mem hf hdf), mul_one]

theorem oneCellCombine_mul (x y : OddExtension B.obj) :
    oneCellCombine hf hdf (x * y) = oneCellCombine hf hdf x * oneCellCombine hf hdf y := by
  have h₁ : (oneCell hf hdf).incl.hom.toAlgHom x.fst *
      (oneCellGen hf hdf * (oneCell hf hdf).incl.hom.toAlgHom y.snd) =
        oneCellGen hf hdf *
          (oneCell hf hdf).incl.hom.toAlgHom (Twist.twist B.obj x.fst * y.snd) := by
    rw [← mul_assoc, incl_mul_oneCellGen, mul_assoc, map_mul]
  have h₂ : oneCellGen hf hdf * (oneCell hf hdf).incl.hom.toAlgHom x.snd *
      (oneCellGen hf hdf * (oneCell hf hdf).incl.hom.toAlgHom y.snd) = 0 := by
    rw [← mul_assoc, mul_assoc (oneCellGen hf hdf), incl_mul_oneCellGen, ← mul_assoc,
      oneCellGen_mul_self, zero_mul, zero_mul]
  rw [oneCellCombine_apply, oneCellCombine_apply, oneCellCombine_apply, mul_fst, mul_snd, add_mul,
    mul_add, mul_add, h₁, h₂, map_add, mul_add, map_mul, map_mul,
    mul_assoc (oneCellGen hf hdf) ((oneCell hf hdf).incl.hom.toAlgHom x.snd), map_mul]
  abel

/-- **A cell of degree one is an odd cell.** -/
theorem oneCell_isOddCell : IsOddCell (oneCell hf hdf).incl.hom f (oneCellGen hf hdf) := by
  have hy : ∀ _ : PUnit.{u + 1},
      (OddExtension.mk' 0 1 : OddExtension B.obj) ∈ (adjoinOdd B f hf hdf).obj.deg ((1 : ℕ) : ℤ) :=
    fun _ => ⟨zero_mem _, by simpa using SetLike.one_mem_graded B.obj.deg⟩
  have hd : ∀ _ : PUnit.{u + 1}, (adjoinOdd B f hf hdf).obj.d (OddExtension.mk' 0 1) =
      (adjoinOddIncl B f hf hdf).hom.toAlgHom f := fun _ =>
    OddExtension.ext (show B.obj.d 0 + f * 1 = f by rw [map_zero, zero_add, mul_one])
      (show -B.obj.d 1 = 0 by rw [DGAlgCat.d_unit, neg_zero])
  let F : (oneCell hf hdf).total ⟶ adjoinOdd B f hf hdf :=
    CellExtension.liftCycles _ _ _ _ (adjoinOddIncl B f hf hdf)
      (y := fun _ => OddExtension.mk' 0 1) hy hd
  have hF₁ (a : B.obj.carrier) :
      F.hom.toAlgHom ((oneCell hf hdf).incl.hom.toAlgHom a) = OddExtension.mk' a 0 :=
    congrArg (fun G : B ⟶ adjoinOdd B f hf hdf => G.hom.toAlgHom a)
      (CellExtension.incl_liftCycles _ _ _ _ (adjoinOddIncl B f hf hdf)
        (y := fun _ => OddExtension.mk' 0 1) hy hd)
  have hF₂ : F.hom.toAlgHom (oneCellGen hf hdf) = OddExtension.mk' 0 1 :=
    CellExtension.liftCycles_gen _ _ _ _ (adjoinOddIncl B f hf hdf)
      (y := fun _ => OddExtension.mk' 0 1) hy hd PUnit.unit
  let G : OddExtension B.obj →ₐ[k] (oneCell hf hdf).total.obj.carrier :=
    AlgHom.ofLinearMap (oneCellCombine hf hdf)
      (by rw [oneCellCombine_apply, one_fst, one_snd, map_one, map_zero, mul_zero, add_zero])
      (oneCellCombine_mul hf hdf)
  refine IsOddCell.of_comm hf (oneCellGen_mem hf hdf) (d_oneCellGen hf hdf)
    (oneCellGen_mul_self hf hdf) ⟨fun p q h => ?_, fun c => ?_⟩
  · have hp (r : B.obj.carrier × B.obj.carrier) : F.hom.toAlgHom
        ((oneCell hf hdf).incl.hom.toAlgHom r.1 +
          oneCellGen hf hdf * (oneCell hf hdf).incl.hom.toAlgHom r.2) =
        OddExtension.mk' r.1 r.2 := by
      rw [map_add, map_mul, hF₁, hF₁, hF₂]
      exact OddExtension.ext (show r.1 + 0 * r.2 = r.1 by rw [zero_mul, add_zero])
        (show 0 + (1 * r.2 + Twist.twist B.obj 0 * 0) = r.2 by
          rw [one_mul, mul_zero, add_zero, zero_add])
    have h' := (hp p).symm.trans ((congrArg F.hom.toAlgHom h).trans (hp q))
    exact Prod.ext (congrArg OddExtension.fst h') (congrArg OddExtension.snd h')
  · have hGF : G.comp F.hom.toAlgHom = AlgHom.id k _ := by
      refine CellExtension.algHom_ext (E := oneCell hf hdf) (fun a => ?_) fun i => ?_
      · refine (congrArg G (hF₁ a)).trans ?_
        show oneCellCombine hf hdf (OddExtension.mk' a 0) = _
        rw [oneCellCombine_apply, mk_fst, mk_snd, map_zero, mul_zero, add_zero]
        rfl
      · refine (congrArg G hF₂).trans ?_
        show oneCellCombine hf hdf (OddExtension.mk' 0 1) = _
        rw [oneCellCombine_apply, mk_fst, mk_snd, map_zero, map_one, zero_add, mul_one]
        rfl
    let x : OddExtension B.obj := F.hom.toAlgHom c
    exact ⟨(x.fst, x.snd), DFunLike.congr_fun hGF c⟩

end DerivedGeometry
