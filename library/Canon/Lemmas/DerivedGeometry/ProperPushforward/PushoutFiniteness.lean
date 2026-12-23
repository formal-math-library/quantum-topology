import Canon.Lemmas.DerivedGeometry.BaseChange.CellModules
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells.Homology
import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.ProperPushforward.FiniteHomologyTransfer

/-!
# Pushouts of algebras almost of finite type

Let `E` and `F` be cell extensions of a semifree algebra `R` over a Noetherian ring, all three
with `H₀` of finite type and homology finitely generated over it.  Finitely many variables of
degree zero give an extension `R[x]` mapping onto `H₀(E)`, over which `E` has a resolution with
finitely many generators in each degree; extended to `F[x]` it is quasi-isomorphic to the cobase
change of `F` along `R ⟶ E`, so that has the same finiteness properties.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.6.

## Main results

* `DerivedGeometry.CellExtension.finiteType_and_hasFiniteHomology_push`: the finiteness of the
  pushout.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The cobase change of an extension by variables is one. -/
theorem push_withVariables {B B' : CommDGAlgCat.{u} k} (σ : Type u) (f : B ⟶ B') :
    (withVariables B σ).push f = withVariables B' σ := by
  unfold withVariables push ofCycles
  congr 1
  funext i
  exact (pushCoeff_coeff _ f 0).trans (by rw [map_zero])

section Generic

variable {A B C D : DGAlgCat.{u} k} {φ : A ⟶ C} {ι : A ⟶ B} {ψ : B ⟶ D} {j : C ⟶ D}
  {M : SemifreeModule A} {N : SemifreeModule C}

/-- A map over the left side of a square of algebras, pushed to the opposite corner. -/
def pushedMap (g : M.toDGModule ⟶ N.toDGModule.restrictScalars φ)
    (h : ∀ a, ψ.toAlgHom (ι.toAlgHom a) = j.toAlgHom (φ.toAlgHom a)) :
    M.toDGModule ⟶ ((N.baseChange j).toDGModule.restrictScalars ψ).restrictScalars ι where
  toLinearMap :=
    { toFun := fun x => N.toBaseChange j (g.toLinearMap x)
      map_add' := fun x y =>
        (congrArg (N.toBaseChange j) (map_add g.toLinearMap x y)).trans
          (map_add (N.toBaseChange j) _ _)
      map_smul' := fun a x =>
        (congrArg (N.toBaseChange j) (g.toLinearMap.map_smul a x)).trans
          ((N.toBaseChange_smul j (φ.toAlgHom a) (g.toLinearMap x)).trans
            (congrArg (· • N.toBaseChange j (g.toLinearMap x)) (h a).symm)) }
  map_mem h' := N.toBaseChange_mem j (g.map_mem h')
  map_d x := (congrArg (N.toBaseChange j) (g.map_d x)).trans (N.toBaseChange_d j _)

omit [Algebra ℚ k] in
/-- A module with finitely generated homology that maps onto the homology of the free module on
one generator gives generators of the homology of the algebra over the source of `ψ`. -/
theorem exists_generators_of_surjective (ψ : B ⟶ D) (j : C ⟶ D) {M' : SemifreeModule B}
    (G : M'.toDGModule ⟶
      ((SemifreeModule.unit C).baseChange j).toDGModule.restrictScalars ψ) {n : ℤ}
    (hG : ∀ y ∈ ((SemifreeModule.unit C).baseChange j).toDGModule.cycles n,
      ∃ x ∈ M'.toDGModule.cycles n,
        (show ((SemifreeModule.unit C).baseChange j).toDGModule.carrier from G.toLinearMap x) - y ∈ ((SemifreeModule.unit C).baseChange j).toDGModule.boundaries n)
    (hM : M'.toDGModule.HasFiniteHomology n) :
    ∃ s : Finset D.carrier, (∀ x ∈ s, x ∈ D.deg n ∧ D.d x = 0) ∧
      ∀ y ∈ D.deg n, D.d y = 0 → y ∈ AddSubgroup.closure
          {w | ∃ a ∈ B.deg 0, B.d a = 0 ∧ ∃ x ∈ s, ψ.toAlgHom a * x = w} ⊔
        (DGModule.self D).boundaries n := by
  classical
  let U := ((SemifreeModule.unit C).baseChange j)
  let v : U.toDGModule.carrier →+ D.carrier :=
    (Finsupp.applyAddHom (PUnit.unit : PUnit.{u + 1}) :
      (PUnit.{u + 1} →₀ D.carrier) →+ D.carrier)
  have hU : ∀ {q : ℤ} {x : U.toDGModule.carrier}, x ∈ U.toDGModule.deg q → v x ∈ D.deg q :=
    fun {q x} hx => by
      have h := hx PUnit.unit
      change v x ∈ D.deg (q - 0) at h
      rwa [sub_zero] at h
  have hdU : ∀ b : D.carrier, U.toDGModule.d (Finsupp.single PUnit.unit b) =
      Finsupp.single PUnit.unit (D.d b) := fun b => by
    refine (SemifreeModule.extendD_single _ PUnit.unit b).trans ?_
    rw [show U.differential PUnit.unit = 0 from Finsupp.mapRange_zero (hf := map_zero j.toAlgHom)]
    change Finsupp.single PUnit.unit (D.d b) +
      Twist.twist D b • (0 : PUnit.{u + 1} →₀ D.carrier) = _
    rw [smul_zero, add_zero]
  have hv : ∀ x, v (U.toDGModule.d x) = D.d (v x) := fun x => by
    conv_lhs => rw [Finsupp.unique_single (show PUnit.{u + 1} →₀ D.carrier from x)]
    exact (congrArg v (hdU _)).trans Finsupp.single_eq_same
  obtain ⟨s, hs, hgen⟩ := hM
  refine ⟨s.image fun x => v (G.toLinearMap x), fun x hx => ?_, fun y hy hdy => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨hU (G.map_mem (hs ha).1), ?_⟩
    refine (hv _).symm.trans ?_
    exact (congrArg v ((G.map_d a).symm.trans
      ((congrArg G.toLinearMap (hs ha).2).trans (map_zero _)))).trans (map_zero v)
  · let e : U.toDGModule.carrier :=
      (Finsupp.single PUnit.unit y : PUnit.{u + 1} →₀ D.carrier)
    have hey : v e = y := Finsupp.single_eq_same
    have he : e ∈ U.toDGModule.cycles n :=
      ⟨U.single_mem hy (add_zero n),
        (hdU y).trans ((congrArg _ hdy).trans (Finsupp.single_zero _))⟩
    obtain ⟨x, hx, c, hc, hxc⟩ := hG e he
    obtain ⟨p, hp, b, ⟨w, hw, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 (hgen hx)
    let vG : M'.toDGModule.carrier →+ D.carrier :=
      AddMonoidHom.mk' (fun z => v (G.toLinearMap z)) fun z z' =>
        (congrArg v (map_add G.toLinearMap z z')).trans (map_add v _ _)
    have hvxc : D.d (v c) = vG p + vG (M'.toDGModule.d w) - y := by
      rw [← map_add, ← hey, ← hv]
      exact (congrArg v hxc).trans (map_sub v _ _)
    rw [show y = vG p + vG (M'.toDGModule.d w) - D.d (v c) by rw [hvxc, sub_sub_cancel]]
    refine sub_mem (add_mem (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right ?_))
      (AddSubgroup.mem_sup_right ⟨v c, hU hc, rfl⟩)
    · refine AddSubgroup.closure_induction (p := fun p _ => vG p ∈ _)
        (fun q hq => ?_) ((map_zero vG).symm ▸ zero_mem _)
        (fun _ _ _ _ h h' => (map_add vG _ _).symm ▸ add_mem h h')
        (fun _ _ h => (map_neg vG _).symm ▸ neg_mem h) hp
      obtain ⟨a, ha, hda, z, hz, rfl⟩ := hq
      exact AddSubgroup.subset_closure ⟨a, ha, hda, _, Finset.mem_image_of_mem _ hz,
        (congrArg v (G.toLinearMap.map_smul a z)).symm⟩
    · exact ⟨vG w, hU (G.map_mem hw),
        ((hv _).symm.trans (congrArg v (G.map_d w).symm))⟩

end Generic

variable {R : (semifreeAlgebras k).Obj} (E F : CellExtension R.1)

variable [IsNoetherianRing k] (hR₀ : Algebra.FiniteType k R.1.zeroHomology)
  (hR : ∀ n, (DGModule.self R.1.obj).HasFiniteHomology n)
  (hE₀ : Algebra.FiniteType k E.total.zeroHomology)
  (hE : ∀ n, (DGModule.self E.total.obj).HasFiniteHomology n)
  (hF₀ : Algebra.FiniteType k F.total.zeroHomology)
  (hF : ∀ n, (DGModule.self F.total.obj).HasFiniteHomology n)

include hR₀ hR hE₀ hE hF₀ hF

set_option maxHeartbeats 800000 in
/-- **The pushout of algebras almost of finite type is almost of finite type**, as a cobase
change of cell extensions. -/
theorem finiteType_and_hasFiniteHomology_push :
    Algebra.FiniteType k (F.push E.incl).total.zeroHomology ∧
      ∀ n, (DGModule.self (F.push E.incl).total.obj).HasFiniteHomology n := by
  classical
  -- variables mapping onto the generators of `H₀` of `E`
  obtain ⟨m, θ, hθ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hE₀
  choose z hz using fun i : ULift.{u} (Fin m) =>
    Ideal.Quotient.mk_surjective (θ (MvPolynomial.X i.down))
  let W := withVariables R.1 (ULift.{u} (Fin m))
  let φ : W.total ⟶ E.total := liftCycles (fun _ => 0) (fun _ => 0) (fun _ => zero_mem _)
    (fun _ => map_zero _) E.incl (y := fun i => (z i).1) (fun i => (z i).2.1)
    fun i => (z i).2.2.trans (map_zero _).symm
  have hφ : Function.Surjective (zeroHomologyMap φ) := by
    have hX : ∀ i, θ (MvPolynomial.X i) ∈ (zeroHomologyMap φ).range := fun i =>
      ⟨CommDGAlgCat.toZeroHomology _ (⟨_, gen_mem_zeroCycles (ULift.up i)⟩ : zeroCycles W.total),
        (congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext
          (show φ.hom.toAlgHom (W.gen (ULift.up i)) = (z (ULift.up i)).1 by exact lift_gen _ _ _ _))).trans
          (hz (ULift.up i))⟩
    intro y
    obtain ⟨p, rfl⟩ := hθ y
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨algebraMap k _ a, by
        rw [AlgHom.commutes]
        exact (θ.commutes a).symm⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hX i
      exact ⟨a * b, by rw [map_mul, map_mul, ha]; exact congrArg _ hb⟩
  have hφc : ∀ b ∈ E.total.obj.deg 0, E.total.obj.d b = 0 → ∃ a ∈ W.total.obj.deg 0,
      W.total.obj.d a = 0 ∧ ∃ c ∈ E.total.obj.deg 1,
        φ.hom.toAlgHom a + E.total.obj.d c = b := fun b hb hdb => by
    obtain ⟨x, hx⟩ := hφ (CommDGAlgCat.toZeroHomology _ (⟨b, hb, hdb⟩ : zeroCycles E.total))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc, hdc⟩ := toZeroHomology_eq_iff.1 hx.symm
    exact ⟨a.1, a.2.1, a.2.2, c, hc, by
      rw [hdc]
      exact add_sub_cancel _ _⟩
  -- connectivity and finiteness of the extensions
  have hneg : ∀ S : (semifreeAlgebras k).Obj, ∀ e < 0, S.1.obj.deg e = ⊥ := fun S e he =>
    S.2.deg_eq_bot e he
  have hWR : ∀ n, (DGModule.self W.total.obj).HasFiniteHomology n := fun n =>
    hasFiniteHomology_withVariables (hR n)
  have hWR₀ : Algebra.FiniteType k W.total.zeroHomology := finiteType_withVariables hR₀
  have : IsNoetherianRing W.total.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  let Fx : CellExtension W.total := F.push W.incl
  let eFx : (withVariables F.total (ULift.{u} (Fin m))).total ≅ Fx.total :=
    eqToIso (congrArg CellExtension.total (push_withVariables _ F.incl)).symm ≪≫
      (W.isPushout_pushHom F.incl).flip.isoIsPushout _ _ (F.isPushout_pushHom W.incl)
  have hFx : ∀ n, (DGModule.self Fx.total.obj).HasFiniteHomology n := fun n =>
    hasFiniteHomology_self_of_iso eFx (hasFiniteHomology_withVariables (hF n))
  have hFx₀ : Algebra.FiniteType k Fx.total.zeroHomology :=
    finiteType_zeroHomology_of_iso eFx (finiteType_withVariables hF₀)
  have : IsNoetherianRing Fx.total.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  let WS : (semifreeAlgebras k).Obj := semifreeTotal W
  let FxS : (semifreeAlgebras k).Obj := semifreeTotal (B := WS) Fx
  -- a resolution of `E` over `W` with finitely many generators in each degree
  let N := SemifreeModule.unit E.total.obj
  let D := Fx.push φ
  obtain ⟨M, hMdeg, hMlow, f, hf, hfiso⟩ :=
    DGModule.exists_finiteCells_resolution (R := W.total) (hneg WS) hWR
      (N.toDGModule.restrictScalars φ.hom) (a := 0)
      (fun n hn x hx => by
        obtain rfl : x = 0 := Finsupp.ext fun j => (Submodule.mem_bot k).1
          (hneg (semifreeTotal E) (n - N.degree j) (by show n - 0 < 0; omega) ▸ hx.1 j)
        exact zero_mem _)
      fun n => DGModule.hasFiniteHomology_restrictScalars φ.hom _ hφc
        ((hasFiniteHomology_unit_iff n).2 (hE n))
  let g : M.toDGModule ⟶ N.toDGModule.restrictScalars φ.hom :=
    { toLinearMap := { f with map_smul' := DGModule.gradedHom_zero_smul hf.1 }
      map_mem := fun h => by simpa using hf.1.1 h
      map_d := fun x => (DGModule.d_apply_of_mem_homCycles hf x).symm }
  have hg : DGModule.quasiIsomorphisms W.total.obj g := fun n =>
    ⟨fun y hy => by
      obtain ⟨x, hx, h⟩ := (hfiso n).1 y hy
      exact ⟨x, hx, QuotientAddGroup.eq_iff_sub_mem.1 h⟩, (hfiso n).2⟩
  let Q := (N.baseChange D.incl.hom).toDGModule.restrictScalars (Fx.pushHom φ).hom
  let g' : M.toDGModule ⟶ Q.restrictScalars Fx.incl.hom :=
    pushedMap (ι := Fx.incl.hom) (ψ := (Fx.pushHom φ).hom) (j := D.incl.hom) g fun a =>
      congrArg (fun h : W.total ⟶ D.total => h.hom.toAlgHom a) (Fx.incl_pushHom φ)
  let G := DGModule.baseChangeLift Fx.incl.hom g'
  have hG : ∀ x, G.toLinearMap (M.toBaseChange Fx.incl.hom x) =
      N.toBaseChange D.incl.hom (g.toLinearMap x) := fun x =>
    congrArg (fun h : M.toDGModule ⟶ Q.restrictScalars Fx.incl.hom => h.toLinearMap x)
      (DGModule.toBaseChangeHom_baseChangeLift Fx.incl.hom g')
  have hGq := Fx.quasiIsomorphisms_push φ
    (fun e he a ha => (Submodule.mem_bot k).1 (hneg WS e he ▸ ha))
    (fun e he a ha => (Submodule.mem_bot k).1 (hneg (semifreeTotal E) e he ▸ ha)) hg G hG
  have hM' : ∀ n, (M.baseChange Fx.incl.hom).toDGModule.HasFiniteHomology n := fun n =>
    SemifreeModule.hasFiniteHomology_of_finite_degree (R := Fx.total) (hneg FxS) hFx _
      (a := 0) hMdeg hMlow n
  -- the cobase change is generated over `Fx` by the images of the generators
  let ψ := Fx.pushHom φ
  have hkey := fun n => exists_generators_of_surjective ψ.hom D.incl.hom G
    (fun y hy => (hGq n).1 y hy) (hM' n)
  choose s hs hgen using hkey
  have hT : ∀ n, (DGModule.self D.total.obj).HasFiniteHomology n := fun n =>
    hasFiniteHomology_self_of_generators ψ (s n) (hs n) (hgen n)
  have hT₀ : Algebra.FiniteType k D.total.zeroHomology :=
    finiteType_zeroHomology_of_generators ψ hFx₀ (s 0) (hs 0) (hgen 0)
  -- the two cobase changes are pushouts of the same span
  have hcomp : W.incl ≫ φ = E.incl := incl_lift _ _ _
  have sq : IsPushout F.incl E.incl (F.pushHom W.incl ≫ Fx.pushHom φ) D.incl := by
    have := (F.isPushout_pushHom W.incl).paste_vert (Fx.isPushout_pushHom φ)
    rwa [hcomp] at this
  let e : D.total ≅ (F.push E.incl).total := sq.isoIsPushout _ _ (F.isPushout_pushHom E.incl)
  exact ⟨finiteType_zeroHomology_of_iso e hT₀, fun n => hasFiniteHomology_self_of_iso e (hT n)⟩

end DerivedGeometry.CellExtension
