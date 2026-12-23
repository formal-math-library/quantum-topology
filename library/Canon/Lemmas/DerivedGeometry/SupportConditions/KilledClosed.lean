import Canon.Lemmas.DerivedGeometry.DGModule.ConeFactor
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SupportConditions.CofibreClosed
import Canon.Lemmas.DerivedGeometry.SupportConditions.StrictOperators

/-!
# Modules killed by strictly natural operators are built from their cones

For a class closed under cofibres, the modules whose cone of a strictly natural operator lies in
it form such a class again.  A module killed by operators is a retract of its iterated cone, so it
lies in every class closed under cofibres and retracts which contains the iterated cones of the
modules it is built from.

## Main results

* `DerivedGeometry.SemifreeModule.isCofibreClosed_coneLocus`: the locus;
* `DerivedGeometry.SemifreeModule.exists_retract_operatorCone`: retracts of cones;
* `DerivedGeometry.SemifreeModule.prop_of_killed`: the generation statement;
* `DerivedGeometry.DG.homComp_strict_eq_zero`: functions killing the identity kill the operator.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SemifreeModule

open DGModule (quasiIsomorphisms homClass homCycleOfHom homComp homCycles homId homD)

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- R.obj shift of an acyclic module is acyclic. -/
theorem homologyVanishes_shift {M : SemifreeModule R.obj} (hM : ∀ m, M.toDGModule.HomologyVanishes m)
    (n m : ℤ) : (M.shift n).toDGModule.HomologyVanishes m := by
  obtain ⟨i, r, hri, -⟩ := M.exists_shiftCycles n
  rintro x ⟨hx, hdx⟩
  have hd : M.toDGModule.d (i.1 x) = ((-n).negOnePow : ℤ) • i.1 ((M.shift n).toDGModule.d x) :=
    sub_eq_zero.1 (DFunLike.congr_fun i.2.2 x)
  obtain ⟨w, hw, hwx⟩ := hM (m + -n) (show i.1 x ∈ M.toDGModule.cycles (m + -n) from
    ⟨i.2.1.1 hx, hd.trans ((congrArg (fun y => ((-n).negOnePow : ℤ) • i.1 y) hdx).trans
      (by rw [map_zero, smul_zero]))⟩)
  refine ⟨(n.negOnePow : ℤ) • r.1 w, zsmul_mem (by
    have h := r.2.1.1 hw
    rwa [show m + -n + 1 + n = m + 1 by ring] at h) _, ?_⟩
  have hr : (M.shift n).toDGModule.d (r.1 w) = (n.negOnePow : ℤ) • r.1 (M.toDGModule.d w) :=
    sub_eq_zero.1 (DFunLike.congr_fun r.2.2 w)
  rw [map_zsmul, hr, hwx, hri, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul]

namespace IsCofibreClosed

variable {Q : SemifreeModule R.obj → Prop} (hQ : IsCofibreClosed Q)
include hQ

/-- The cone of a map of acyclic modules is in the class. -/
theorem cone_of_acyclic {M N : SemifreeModule R.obj} (f : M.toDGModule ⟶ N.toDGModule)
    (hM : ∀ m, M.toDGModule.HomologyVanishes m) (hN : ∀ m, N.toDGModule.HomologyVanishes m) :
    Q (cone f) :=
  hQ.of_acyclic fun _ => homologyVanishes_cone f (hM _) (hN _)

end IsCofibreClosed

variable {d : ℤ} {Φ : ∀ F : SemifreeModule R.obj, F.toDGModule.carrier →+ F.toDGModule.carrier}
  (hΦ : ∀ F, Φ F ∈ homCycles F.toDGModule F.toDGModule d)

/-- **The modules whose operator cones are in a class closed under cofibres form one.** -/
theorem isCofibreClosed_coneLocus (hs : IsStrictFamily Φ) {Q : SemifreeModule R.obj → Prop}
    (hQ : IsCofibreClosed Q) :
    IsCofibreClosed fun X => Q (cone (X.operatorMap ⟨Φ X, hΦ X⟩)) where
  quasiIso {M N} f hf := by
    obtain ⟨K, P, P', i, j, q, q', h, h', e, e', hq, hq', hP, hP'⟩ :=
      exists_common_extension f hf
    obtain ⟨I, J, hIJ⟩ := hq.exists_operatorCone hs hΦ
    obtain ⟨I', J', hIJ'⟩ := hq'.exists_operatorCone hs hΦ
    have hc := hQ.cone_of_acyclic (P.operatorMap ⟨Φ P, hΦ P⟩) (homologyVanishes_shift hP d) hP
    have hc' :=
      hQ.cone_of_acyclic (P'.operatorMap ⟨Φ P', hΦ P'⟩) (homologyVanishes_shift hP' d) hP'
    exact ⟨fun hm => hQ.sub hIJ' (hQ.middle hIJ hm hc) hc',
      fun hn => hQ.sub hIJ (hQ.middle hIJ' hn hc') hc⟩
  middle hq hL hP := by
    obtain ⟨I, J, hIJ⟩ := hq.exists_operatorCone hs hΦ
    exact hQ.middle hIJ hL hP
  quotient hq hL hK := by
    obtain ⟨I, J, hIJ⟩ := hq.exists_operatorCone hs hΦ
    exact hQ.quotient hIJ hL hK
  sub hq hK hP := by
    obtain ⟨I, J, hIJ⟩ := hq.exists_operatorCone hs hΦ
    exact hQ.sub hIJ hK hP
  nonempty :=
    let Z : SemifreeModule R.obj := sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.obj)
    have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
    have hZ : ∀ m, Z.toDGModule.HomologyVanishes m := fun m (x : Z.basis →₀ R.obj.carrier) _ =>
      (Subsingleton.elim 0 x : (0 : Z.basis →₀ R.obj.carrier) = x) ▸ zero_mem _
    ⟨Z, hQ.cone_of_acyclic _ (homologyVanishes_shift hZ d) hZ⟩

/-- R.obj retract `c` of `X` is a retract of the cone of an operator killing the maps into `c`. -/
theorem exists_retract_operatorCone {c X : SemifreeModule R.obj} (i : c.toDGModule ⟶ X.toDGModule)
    (r : X.toDGModule ⟶ c.toDGModule)
    (hir : homClass (homCycleOfHom (i ≫ r)) = homId c.toDGModule)
    (hkill : homComp (add_zero d) (homClass (homCycleOfHom r)) (homClass ⟨Φ X, hΦ X⟩) = 0) :
    ∃ (i' : c.toDGModule ⟶ (cone (X.operatorMap ⟨Φ X, hΦ X⟩)).toDGModule)
      (r' : (cone (X.operatorMap ⟨Φ X, hΦ X⟩)).toDGModule ⟶ c.toDGModule),
      homClass (homCycleOfHom (i' ≫ r')) = homId c.toDGModule := by
  obtain ⟨H, hH, hd⟩ := (DGModule.homClass_eq_zero_iff _).1
    ((DGModule.homComp_homClass _ _ _).symm.trans hkill)
  let v : X.basis → c.toDGModule.carrier := fun j => H (X.gen j).val
  have hv : ∀ j : (X.shift d).basis, v j ∈ c.toDGModule.deg ((X.shift d).degree j + 1) := fun j => by
    show _ ∈ c.toDGModule.deg (X.degree j + d + 1)
    rw [add_assoc]
    exact hH.1 (X.gen_mem j)
  have hnull : homClass (homCycleOfHom (X.operatorMap ⟨Φ X, hΦ X⟩ ≫ r)) = 0 := by
    refine (DGModule.homClass_eq_zero_iff _).2
      ⟨(X.shift d).extendDeg 1 v, extendDeg_mem 1 hv, (X.shift d).gradedHom_ext
        (by simpa using DGModule.homD_mem _ _ (extendDeg_mem 1 hv))
        (homCycleOfHom _).2.1 fun (j : X.basis) => ?_⟩
    refine Eq.trans ?_ (congrArg r.toLinearMap (operatorMap_gen X ⟨Φ X, hΦ X⟩ j)).symm
    have e : homD X.toDGModule c.toDGModule (d + 1) H (X.gen j).val =
        r.toLinearMap (Φ X (X.gen j).val) := DFunLike.congr_fun hd _
    rw [DGModule.homD_apply, X.d_gen] at e
    refine Eq.trans ?_ e
    rw [DGModule.homD_apply]
    refine congrArg₂ (· - ·) (congrArg _ (extendDeg_gen (F := X.shift d) 1 v j)) ?_
    have hHx : ∀ y : X.basis →₀ R.obj.carrier,
        H y = Finsupp.linearCombination R.obj.carrier v (X.suspend (d + 1) y) := fun y =>
      (apply_congr hH (extendDeg_mem (d + 1) fun j => hH.1 (X.gen_mem j)) y
        fun l _ => (extendDeg_gen (d + 1) v l).symm).trans
          (extendDeg_eq_linearCombination (d + 1) v y)
    have hsusp : ∀ y : X.basis →₀ R.obj.carrier,
        (X.shift d).suspend 1 (X.suspend d y) = X.suspend (d + 1) y := fun y => Finsupp.ext fun l => by
      show Twist.twistPow R.obj 1 (Twist.twistPow R.obj d (y l)) = Twist.twistPow R.obj (d + 1) (y l)
      rw [Twist.twistPow_twistPow, add_comm]
    have hS : ∀ y : X.basis →₀ R.obj.carrier, (X.shift d).extendDeg 1 v (X.suspend d y) = H y :=
      fun y => (extendDeg_eq_linearCombination (F := X.shift d) 1 v _).trans
        ((congrArg (Finsupp.linearCombination R.obj.carrier v) (hsusp y)).trans (hHx y).symm)
    refine (congrArg (fun z => ((1 : ℤ).negOnePow : ℤ) • (X.shift d).extendDeg 1 v z)
      ((X.shift d).d_gen j)).trans ?_
    show ((1 : ℤ).negOnePow : ℤ) •
      (X.shift d).extendDeg 1 v ((d.negOnePow : ℤ) • X.suspend d (X.differential j)) = _
    refine (congrArg (((1 : ℤ).negOnePow : ℤ) • ·) ((map_zsmul ((X.shift d).extendDeg 1 v) _ _).trans
      (congrArg _ (hS _)))).trans ?_
    rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, add_comm]
  obtain ⟨r', hr'⟩ := exists_coneIncl_comp_eq _ r hnull
  exact ⟨i ≫ coneIncl _, r', by rw [Category.assoc, hr', hir]⟩

omit hΦ d Φ in
/-- **R.obj killed module is built from the iterated cones.**  Let `c` be built from `G 0` and killed by
strictly natural operators, the `i`-th having cones built from `G (i + 1)` on `G i`.  Then every
class closed under cofibres and retracts that contains the last `G` contains `c`. -/
theorem prop_of_killed {r : ℕ} {d : Fin r → ℤ}
    (Φ : Fin r → ∀ F : SemifreeModule R.obj, F.toDGModule.carrier →+ F.toDGModule.carrier)
    (hΦ : ∀ i F, Φ i F ∈ homCycles F.toDGModule F.toDGModule (d i))
    (hs : ∀ i, IsStrictFamily (Φ i)) (G : ℕ → SemifreeModule R.obj → Prop) (c : SemifreeModule R.obj)
    (hkill : ∀ (i : Fin r) (X : SemifreeModule R.obj) (u : X.toDGModule ⟶ c.toDGModule),
      homComp (add_zero (d i)) (homClass (homCycleOfHom u)) (homClass ⟨Φ i X, hΦ i X⟩) = 0)
    (hc : ∀ Q, IsCofibreClosed Q → (∀ X, G 0 X → Q X) → Q c)
    (hstep : ∀ (i : Fin r) Q, IsCofibreClosed Q → (∀ X, G (i + 1) X → Q X) → ∀ X, G i X →
      Q (cone (X.operatorMap ⟨Φ i X, hΦ i X⟩)))
    (Q : SemifreeModule R.obj → Prop) (hQ : IsCofibreClosed Q)
    (hret : ∀ {M N : SemifreeModule R.obj} (a : M.toDGModule ⟶ N.toDGModule)
      (b : N.toDGModule ⟶ M.toDGModule),
      homClass (homCycleOfHom (a ≫ b)) = homId M.toDGModule → Q N → Q M)
    (hG : ∀ X, G r X → Q X) : Q c := by
  suffices h : ∀ s ≤ r, ∃ (X : SemifreeModule R.obj) (a : c.toDGModule ⟶ X.toDGModule)
      (b : X.toDGModule ⟶ c.toDGModule), homClass (homCycleOfHom (a ≫ b)) = homId c.toDGModule ∧
        ∀ Q, IsCofibreClosed Q → (∀ Y, G s Y → Q Y) → Q X by
    obtain ⟨X, a, b, hab, hX⟩ := h r le_rfl
    exact hret a b hab (hX Q hQ hG)
  intro s hsr
  induction s with
  | zero =>
    exact ⟨c, 𝟙 _, 𝟙 _, congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)), hc⟩
  | succ s ih =>
    obtain ⟨X, a, b, hab, hX⟩ := ih (by omega)
    let i : Fin r := ⟨s, hsr⟩
    obtain ⟨a', b', hab'⟩ := exists_retract_operatorCone (hΦ i) a b hab (hkill i X b)
    exact ⟨_, a', b', hab', fun Q hQ hG' =>
      hX _ (isCofibreClosed_coneLocus (hΦ i) (hs i) hQ) (hstep i Q hQ hG')⟩

end DerivedGeometry.SemifreeModule

namespace DerivedGeometry.DG

open DGModule (homClass homCycleOfHom homComp homCycles homId homHomology)

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- A function killing the identity of `c` kills the maps into `c` after its operator. -/
theorem homComp_strict_eq_zero [Fact (IsSemifree R)] {j : ℕ} {f : SingularityRing R}
    (hf : f ∈ degreeTwoPart R ^ j) {d : ℤ} (hd : d = -2 * j)
    {Φ : ∀ F : SemifreeModule R.obj, F.toDGModule.carrier →+ F.toDGModule.carrier}
    (hΦ : ∀ F, Φ F ∈ homCycles F.toDGModule F.toDGModule d)
    (hact : ∀ (F G : SemifreeModule R.obj) (n l : ℤ) (h₂ : d + n = l)
      (y : homHomology F.toDGModule G.toDGModule n),
      f • DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y =
        DirectSum.of _ l (homComp h₂ y (homClass ⟨Φ F, hΦ F⟩)))
    {c : SemifreeModule R.obj}
    (hc : f • DirectSum.of (fun m => homHomology c.toDGModule c.toDGModule m) 0
      (homId c.toDGModule) = 0)
    (X : SemifreeModule R.obj) (u : X.toDGModule ⟶ c.toDGModule) :
    homComp (add_zero d) (homClass (homCycleOfHom u)) (homClass ⟨Φ X, hΦ X⟩) = 0 := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_natural_class hf hd
  have hθc : θ c = 0 := by
    rw [hθ' c c 0 d (add_zero d), homComp_homId_left] at hc
    exact DirectSum.of_injective (β := fun m => homHomology c.toDGModule c.toDGModule m) _
      (hc.trans (map_zero _).symm)
  refine DirectSum.of_injective (β := fun m => homHomology X.toDGModule c.toDGModule m) d ?_
  rw [← hact X c 0 d (add_zero d), hθ' X c 0 d (add_zero d), ← hθ X c 0 d (zero_add d) (add_zero d),
    hθc, map_zero, AddMonoidHom.zero_apply]

end DerivedGeometry.DG
