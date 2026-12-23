import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.ModuleTensor
import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# Maps out of semifree modules and quasi-isomorphisms

Composition with a quasi-isomorphism is bijective on homotopy classes of maps out of a semifree
module, in every degree.  The values of the lift and of the homotopy on the generators are
chosen by recursion on the rank.

* `DerivedGeometry.DGModule.IsQuasiIsoMap p`: the lifting form of a quasi-isomorphism.
* `DerivedGeometry.SemifreeModule.extendDeg`: linear maps of a given degree from their values on
  the generators.
* `DerivedGeometry.SemifreeModule.exists_lift_homotopy`: the recursion.
* `DerivedGeometry.SemifreeModule.homComp_bijective`: the consequence for homotopy classes.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

open Twist DGModule

namespace DGModule

variable {V W : DGModule A}

/-- The lifting property in degree `n`: a cycle of degree `n` whose image is a boundary is a
boundary, and the primitive of the image lifts up to a boundary of the target. -/
def LiftsAt (p : homCycles V W 0) (n : ℤ) : Prop :=
  ∀ z ∈ V.cycles n, ∀ w ∈ W.deg (n + 1), W.d w = p.1 z →
    ∃ v ∈ V.deg (n + 1), ∃ h ∈ W.deg (n + 1 + 1), V.d v = z ∧ W.d h = p.1 v - w

/-- A map is a quasi-isomorphism when it has the lifting property in every degree. -/
def IsQuasiIsoMap (p : homCycles V W 0) : Prop :=
  ∀ n, LiftsAt p n

theorem homCycles_zero_mem (p : homCycles V W 0) {n : ℤ} {x : V.carrier} (hx : x ∈ V.deg n) :
    p.1 x ∈ W.deg n := by
  simpa using p.2.1.1 hx

theorem homCycles_zero_d (p : homCycles V W 0) (x : V.carrier) : p.1 (V.d x) = W.d (p.1 x) := by
  have h : homD V W 0 p.1 x = 0 := DFunLike.congr_fun (show homD V W 0 p.1 = 0 from p.2.2) x
  rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero] at h
  exact h.symm

/-- Where the homology of source and target vanishes, every map has the lifting property. -/
theorem liftsAt_of_homologyVanishes (p : homCycles V W 0) {n : ℤ} (hV : V.HomologyVanishes n)
    (hW : W.HomologyVanishes (n + 1)) : LiftsAt p n := by
  intro z hz w hw hwz
  obtain ⟨v, hv, hdv⟩ := hV hz
  obtain ⟨h, hh, hdh⟩ := hW (AddSubgroup.mem_inf.2
    ⟨sub_mem (H := W.deg (n + 1)) (homCycles_zero_mem p hv) hw, by
      change W.d (p.1 v - w) = 0
      rw [map_sub, ← homCycles_zero_d p, hdv, hwz, sub_self]⟩)
  exact ⟨v, hv, h, hh, hdv, hdh⟩

/-- The two halves of bijectivity on homology give a quasi-isomorphism. -/
theorem isQuasiIsoMap_of_homology (p : homCycles V W 0)
    (hsurj : ∀ n, ∀ y ∈ W.cycles n, ∃ x ∈ V.cycles n, p.1 x - y ∈ W.boundaries n)
    (hinj : ∀ n, ∀ x ∈ V.cycles n, p.1 x ∈ W.boundaries n → x ∈ V.boundaries n) :
    IsQuasiIsoMap p := by
  intro n z hz w hw hwz
  obtain ⟨v, hv, hdv⟩ := hinj n z hz ⟨w, hw, hwz⟩
  obtain ⟨c, hc, h, hh, hdh⟩ := hsurj (n + 1) (p.1 v - w)
    (AddSubgroup.mem_inf.2 ⟨sub_mem (H := W.deg (n + 1)) (homCycles_zero_mem p hv) hw, by
      change W.d (p.1 v - w) = 0
      rw [map_sub, ← homCycles_zero_d p, hdv, hwz, sub_self]⟩)
  refine ⟨v - c, sub_mem hv hc.1, -h, neg_mem hh, ?_, ?_⟩
  · rw [map_sub, hdv, show V.d c = 0 from hc.2, sub_zero]
  · rw [map_neg, hdh, map_sub]
    abel

end DGModule

namespace SemifreeModule

variable (F : SemifreeModule A) {V W : DGModule A}

/-- The map of degree `n`, linear up to the Koszul sign, with given values on the generators. -/
noncomputable def extendDeg (n : ℤ) (v : F.basis → V.carrier) :
    F.toDGModule.carrier →+ V.carrier :=
  (Finsupp.liftAddHom fun i => AddMonoidHom.mk'
    (fun c : A.carrier => twistPow A n c • v i) fun a b => by rw [map_add, add_smul] :
    (F.basis →₀ A.carrier) →+ V.carrier)

variable {F}

theorem extendDeg_single (n : ℤ) (v : F.basis → V.carrier) (i : F.basis) (c : A.carrier) :
    F.extendDeg n v (Finsupp.single i c) = twistPow A n c • v i :=
  Finsupp.liftAddHom_apply_single _ i c

theorem extendDeg_gen (n : ℤ) (v : F.basis → V.carrier) (i : F.basis) :
    F.extendDeg n v (F.gen i).val = v i := by
  refine (extendDeg_single n v i 1).trans ?_
  rw [twistPow_apply n (SetLike.one_mem_graded A.deg), mul_zero, Int.negOnePow_zero, Units.val_one,
    one_smul, one_smul]

theorem extendDeg_smul (n : ℤ) (v : F.basis → V.carrier) (a : A.carrier)
    (x : F.basis →₀ A.carrier) :
    F.extendDeg n v (a • x) = twistPow A n a • F.extendDeg n v x := by
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [smul_zero]
    exact (map_zero (F.extendDeg n v)).trans
      ((congrArg (_ • ·) (map_zero (F.extendDeg n v))).trans (smul_zero _)).symm
  | add x y hx hy =>
    rw [smul_add]
    exact (map_add (F.extendDeg n v) _ _).trans ((congrArg₂ (· + ·) hx hy).trans
      ((smul_add _ _ _).symm.trans (congrArg (_ • ·) (map_add (F.extendDeg n v) x y).symm)))
  | single i c =>
    rw [Finsupp.smul_single, smul_eq_mul, extendDeg_single, extendDeg_single, twistPow_mul,
      mul_smul]

theorem extendDeg_mem (n : ℤ) {v : F.basis → V.carrier}
    (hv : ∀ i, v i ∈ V.deg (F.degree i + n)) :
    F.extendDeg n v ∈ gradedHom F.toDGModule V n := by
  refine ⟨fun {m} (x : F.basis →₀ A.carrier) hx => ?_, fun {e a} ha x => ?_⟩
  · conv => arg 2; rw [← x.sum_single]
    rw [Finsupp.sum]
    refine (map_sum (F.extendDeg n v) _ _).symm ▸ sum_mem fun i _ => ?_
    rw [extendDeg_single, show m + n = (m - F.degree i) + (F.degree i + n) by ring]
    exact V.smul_mem (twistPow_mem n (hx i)) (hv i)
  · refine (extendDeg_smul n v a x).trans ?_
    rw [twistPow_apply n ha, smul_assoc]

/-- Linear maps agreeing on the generators that occur in an element agree on it. -/
theorem apply_congr {n : ℤ} {f g : F.toDGModule.carrier →+ V.carrier}
    (hf : f ∈ gradedHom F.toDGModule V n) (hg : g ∈ gradedHom F.toDGModule V n)
    (x : F.basis →₀ A.carrier) (h : ∀ j, x j ≠ 0 → f (F.gen j).val = g (F.gen j).val) :
    f x = g x := by
  rw [← x.sum_single, Finsupp.sum]
  refine (map_sum f _ _).trans ((Finset.sum_congr rfl fun j hj => ?_).trans (map_sum g _ _).symm)
  have key : ∀ c : A.carrier,
      f ((Finsupp.single j c : F.basis →₀ A.carrier) : F.toDGModule.carrier) =
        g ((Finsupp.single j c : F.basis →₀ A.carrier) : F.toDGModule.carrier) := by
    intro c
    induction c using DirectSum.Decomposition.inductionOn A.deg with
    | zero =>
      rw [Finsupp.single_zero]
      exact (map_zero f).trans (map_zero g).symm
    | add a b ha hb =>
      rw [Finsupp.single_add]
      exact (map_add f _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add g _ _).symm)
    | @homogeneous e c =>
      have hc : (Finsupp.single j (c : A.carrier) : F.basis →₀ A.carrier) =
          (c : A.carrier) • (Finsupp.single j 1 : F.basis →₀ A.carrier) := by simp
      rw [hc]
      refine (hf.2 c.2 (F.gen j).val).trans ?_
      rw [h j (Finsupp.mem_support_iff.1 hj)]
      exact (hg.2 c.2 (F.gen j).val).symm
  exact key (x j)

theorem extendDeg_congr (n : ℤ) {v v' : F.basis → V.carrier} (x : F.basis →₀ A.carrier)
    (h : ∀ j, x j ≠ 0 → v j = v' j) : F.extendDeg n v x = F.extendDeg n v' x := by
  rw [← x.sum_single, Finsupp.sum]
  refine (map_sum (F.extendDeg n v) _ _).trans ((Finset.sum_congr rfl fun j hj => ?_).trans
    (map_sum (F.extendDeg n v') _ _).symm)
  rw [extendDeg_single, extendDeg_single, h j (Finsupp.mem_support_iff.1 hj)]

section Recursion

variable {n : ℤ} (p : homCycles V W 0) (a : homCycles F.toDGModule V n)
  (b : F.toDGModule.carrier →+ W.carrier)

/-- The condition on the values `g` and `h` at one generator. -/
def LiftCondition (g : F.basis → V.carrier) (h : F.basis → W.carrier) (i : F.basis) : Prop :=
  g i ∈ V.deg (F.degree i + (n + 1)) ∧ h i ∈ W.deg (F.degree i + (n + 1 + 1)) ∧
    V.d (g i) = a.1 (F.gen i).val +
      ((n + 1).negOnePow : ℤ) • F.extendDeg (n + 1) g (F.differential i) ∧
    W.d (h i) = p.1 (g i) - b (F.gen i).val +
      ((n + 1 + 1).negOnePow : ℤ) • F.extendDeg (n + 1 + 1) h (F.differential i)

variable {p a b}

theorem exists_lift_step {i : F.basis} (hp : LiftsAt p (F.degree i + n))
    (hb : b ∈ gradedHom F.toDGModule W (n + 1))
    (hdb : homD F.toDGModule W (n + 1) b = p.1.comp a.1)
    {g : F.basis → V.carrier} {h : F.basis → W.carrier}
    (hg : ∀ j, g j ∈ V.deg (F.degree j + (n + 1)))
    (hh : ∀ j, h j ∈ W.deg (F.degree j + (n + 1 + 1)))
    (hlow : ∀ j, F.differential i j ≠ 0 → LiftCondition p a b g h j) :
    ∃ (v : V.carrier) (w : W.carrier), v ∈ V.deg (F.degree i + (n + 1)) ∧
      w ∈ W.deg (F.degree i + (n + 1 + 1)) ∧
      V.d v = a.1 (F.gen i).val +
        ((n + 1).negOnePow : ℤ) • F.extendDeg (n + 1) g (F.differential i) ∧
      W.d w = p.1 v - b (F.gen i).val +
        ((n + 1 + 1).negOnePow : ℤ) • F.extendDeg (n + 1 + 1) h (F.differential i) := by
  let x : F.toDGModule.carrier := F.differential i
  let G := F.extendDeg (n + 1) g
  let H := F.extendDeg (n + 1 + 1) h
  have hG : G ∈ gradedHom F.toDGModule V (n + 1) := extendDeg_mem _ hg
  have hH : H ∈ gradedHom F.toDGModule W (n + 1 + 1) := extendDeg_mem _ hh
  have hx : x ∈ F.toDGModule.deg (F.degree i - 1) := fun j => F.differential_mem i j
  have hdx : F.toDGModule.d x = 0 := F.differential_sq i
  have hgen : F.toDGModule.d (F.gen i).val = x := F.d_gen i
  have h1 : homD F.toDGModule V (n + 1) G x = a.1 x := by
    have hm := homD_mem F.toDGModule V hG
    rw [add_sub_cancel_right] at hm
    refine apply_congr hm a.2.1 _ fun j hj => ?_
    rw [homD_apply, F.d_gen, extendDeg_gen, (hlow j hj).2.2.1, add_sub_cancel_right]
  have hpG : p.1.comp G - b ∈ gradedHom F.toDGModule W (n + 1) := by
    refine sub_mem ?_ hb
    simpa using DGModule.comp_mem_gradedHom p.2.1 hG
  have h2 : homD F.toDGModule W (n + 1 + 1) H x = p.1 (G x) - b x := by
    have hm := homD_mem F.toDGModule W hH
    rw [add_sub_cancel_right] at hm
    refine apply_congr hm hpG _ fun j hj => ?_
    rw [homD_apply, F.d_gen, extendDeg_gen, (hlow j hj).2.2.2, AddMonoidHom.sub_apply,
      AddMonoidHom.comp_apply, extendDeg_gen, add_sub_cancel_right]
  rw [homD_apply, hdx, map_zero, smul_zero, sub_zero] at h1 h2
  have hda : ∀ y, V.d (a.1 y) = (n.negOnePow : ℤ) • a.1 (F.toDGModule.d y) := fun y =>
    sub_eq_zero.1 (DFunLike.congr_fun (show homD F.toDGModule V n a.1 = 0 from a.2.2) y)
  have hdb' : ∀ y, W.d (b y) = p.1 (a.1 y) + ((n + 1).negOnePow : ℤ) • b (F.toDGModule.d y) :=
    fun y => eq_add_of_sub_eq (DFunLike.congr_fun hdb y)
  have hzero : ((n + 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
    rw [Int.negOnePow_succ, Units.val_neg]
  have hzero' : ((n + 1 + 1).negOnePow : ℤ) = (n.negOnePow : ℤ) := by
    rw [Int.negOnePow_succ, Units.val_neg, hzero, neg_neg]
  obtain ⟨v, hv, w, hw, hdv, hdw⟩ := hp
    (a.1 (F.gen i).val + ((n + 1).negOnePow : ℤ) • G x)
    (AddSubgroup.mem_inf.2 ⟨add_mem (s := V.deg (F.degree i + n)) (a.2.1.1 (F.gen i).mem)
        (zsmul_mem (by
        rw [show F.degree i + n = F.degree i - 1 + (n + 1) by ring]
        exact hG.1 hx) _), by
      change V.d (a.1 (F.gen i).val + ((n + 1).negOnePow : ℤ) • G x) = 0
      rw [map_add, map_zsmul, hda, hgen, h1, hzero, neg_smul, add_neg_cancel]⟩)
    (b (F.gen i).val - ((n + 1 + 1).negOnePow : ℤ) • H x)
    (sub_mem (by
        rw [show F.degree i + n + 1 = F.degree i + (n + 1) by ring]
        exact hb.1 (F.gen i).mem) (zsmul_mem (by
        rw [show F.degree i + n + 1 = F.degree i - 1 + (n + 1 + 1) by ring]
        exact hH.1 hx) _))
    (by
      rw [map_sub, map_zsmul, hdb', hgen, h2, map_add, map_zsmul, hzero', hzero, smul_sub,
        neg_smul, neg_smul]
      abel)
  refine ⟨v, w, by rwa [show F.degree i + (n + 1) = F.degree i + n + 1 by ring],
    by rwa [show F.degree i + (n + 1 + 1) = F.degree i + n + 1 + 1 by ring], hdv, ?_⟩
  rw [hdw]
  abel

/-- A cycle into the source and a primitive of its image lift through a quasi-isomorphism. -/
theorem exists_lift_homotopy (hp : ∀ i, LiftsAt p (F.degree i + n))
    (hb : b ∈ gradedHom F.toDGModule W (n + 1))
    (hdb : homD F.toDGModule W (n + 1) b = p.1.comp a.1) :
    ∃ g ∈ gradedHom F.toDGModule V (n + 1), ∃ h ∈ gradedHom F.toDGModule W (n + 1 + 1),
      homD F.toDGModule V (n + 1) g = a.1 ∧
        homD F.toDGModule W (n + 1 + 1) h = p.1.comp g - b := by
  classical
  let Adm := {s : (F.basis → V.carrier) × (F.basis → W.carrier) //
    (∀ j, s.1 j ∈ V.deg (F.degree j + (n + 1))) ∧ ∀ j, s.2 j ∈ W.deg (F.degree j + (n + 1 + 1))}
  have hcongr : ∀ (s t : Adm) (i : F.basis),
      (∀ j, F.differential i j ≠ 0 → s.1.1 j = t.1.1 j ∧ s.1.2 j = t.1.2 j) →
      s.1.1 i = t.1.1 i → s.1.2 i = t.1.2 i →
      LiftCondition p a b s.1.1 s.1.2 i → LiftCondition p a b t.1.1 t.1.2 i := by
    intro s t i hst h₁ h₂ hc
    refine ⟨t.2.1 i, t.2.2 i, ?_, ?_⟩
    · rw [← h₁, ← extendDeg_congr (n + 1) _ fun j hj => (hst j hj).1]
      exact hc.2.2.1
    · rw [← h₁, ← h₂, ← extendDeg_congr (n + 1 + 1) _ fun j hj => (hst j hj).2]
      exact hc.2.2.2
  have hstep : ∀ (r : ℕ) (s : Adm), (∀ i, F.rank i < r → LiftCondition p a b s.1.1 s.1.2 i) →
      ∃ t : Adm, (∀ i, F.rank i < r + 1 → LiftCondition p a b t.1.1 t.1.2 i) ∧
        ∀ i, F.rank i ≠ r → s.1.1 i = t.1.1 i ∧ s.1.2 i = t.1.2 i := by
    intro r s hs
    have H : ∀ i : {i : F.basis // F.rank i = r}, _ := fun i =>
      exists_lift_step (i := i.1) (hp i.1) hb hdb s.2.1 s.2.2 fun j hj =>
        hs j (i.2 ▸ F.rank_lt i.1 j hj)
    choose v w hv hw hdv hdw using H
    let t : Adm := ⟨(fun i => if e : F.rank i = r then v ⟨i, e⟩ else s.1.1 i,
      fun i => if e : F.rank i = r then w ⟨i, e⟩ else s.1.2 i), fun i => by
        dsimp only
        split
        next e => exact hv ⟨i, e⟩
        next => exact s.2.1 i, fun i => by
        dsimp only
        split
        next e => exact hw ⟨i, e⟩
        next => exact s.2.2 i⟩
    have hkeep : ∀ i, F.rank i ≠ r → s.1.1 i = t.1.1 i ∧ s.1.2 i = t.1.2 i := fun i hi =>
      ⟨by simp [t, hi], by simp [t, hi]⟩
    refine ⟨t, fun i hi => ?_, hkeep⟩
    by_cases e : F.rank i = r
    · have h₁ : t.1.1 i = v ⟨i, e⟩ := dif_pos e
      have h₂ : t.1.2 i = w ⟨i, e⟩ := dif_pos e
      have hlow : ∀ j, F.differential i j ≠ 0 → s.1.1 j = t.1.1 j ∧ s.1.2 j = t.1.2 j :=
        fun j hj => hkeep j fun ej => (F.rank_lt i j hj).ne (ej.trans e.symm)
      refine ⟨t.2.1 i, t.2.2 i, ?_, ?_⟩
      · rw [h₁, ← extendDeg_congr (n + 1) _ fun j hj => (hlow j hj).1]
        exact hdv ⟨i, e⟩
      · rw [h₁, h₂, ← extendDeg_congr (n + 1 + 1) _ fun j hj => (hlow j hj).2]
        exact hdw ⟨i, e⟩
    · exact hcongr s t i (fun j hj => hkeep j (by have := F.rank_lt i j hj; omega))
        (hkeep i e).1 (hkeep i e).2 (hs i (by omega))
  choose next hnext hkeep using hstep
  let stage : ∀ r : ℕ, {s : Adm // ∀ i, F.rank i < r → LiftCondition p a b s.1.1 s.1.2 i} :=
    fun r => Nat.rec (motive := fun r => {s : Adm //
        ∀ i, F.rank i < r → LiftCondition p a b s.1.1 s.1.2 i})
      ⟨⟨(0, 0), fun _ => zero_mem _, fun _ => zero_mem _⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      (fun r s => ⟨next r s.1 s.2, hnext r s.1 s.2⟩) r
  have hstable : ∀ i r, F.rank i < r →
      (stage r).1.1.1 i = (stage (F.rank i + 1)).1.1.1 i ∧
        (stage r).1.1.2 i = (stage (F.rank i + 1)).1.1.2 i := by
    intro i r hr
    induction r with
    | zero => exact absurd hr (Nat.not_lt_zero _)
    | succ r ih =>
      rcases eq_or_ne (F.rank i) r with e | e
      · subst e; exact ⟨rfl, rfl⟩
      · have := hkeep r (stage r).1 (stage r).2 i e
        exact ⟨this.1.symm.trans (ih (by omega)).1, this.2.symm.trans (ih (by omega)).2⟩
  let fin : Adm := ⟨(fun i => (stage (F.rank i + 1)).1.1.1 i,
    fun i => (stage (F.rank i + 1)).1.1.2 i), fun i => (stage _).1.2.1 i, fun i => (stage _).1.2.2 i⟩
  have hfin : ∀ i, LiftCondition p a b fin.1.1 fin.1.2 i := fun i =>
    hcongr (stage (F.rank i + 1)).1 fin i
      (fun j hj => hstable j _ (Nat.lt_succ_of_lt (F.rank_lt i j hj)))
      rfl rfl ((stage (F.rank i + 1)).2 i (Nat.lt_succ_self _))
  refine ⟨F.extendDeg (n + 1) fin.1.1, extendDeg_mem _ fin.2.1,
    F.extendDeg (n + 1 + 1) fin.1.2, extendDeg_mem _ fin.2.2, ?_, ?_⟩
  · have hm := homD_mem F.toDGModule V (extendDeg_mem (n + 1) fin.2.1)
    rw [add_sub_cancel_right] at hm
    refine AddMonoidHom.ext fun x => apply_congr hm a.2.1 _ fun j _ => ?_
    rw [homD_apply, F.d_gen, extendDeg_gen, (hfin j).2.2.1, add_sub_cancel_right]
  · have hm := homD_mem F.toDGModule W (extendDeg_mem (n + 1 + 1) fin.2.2)
    rw [add_sub_cancel_right] at hm
    have hpg : p.1.comp (F.extendDeg (n + 1) fin.1.1) - b ∈ gradedHom F.toDGModule W (n + 1) := by
      refine sub_mem ?_ hb
      simpa using DGModule.comp_mem_gradedHom p.2.1 (extendDeg_mem (n + 1) fin.2.1)
    refine AddMonoidHom.ext fun x => apply_congr hm hpg _ fun j _ => ?_
    rw [homD_apply, F.d_gen, extendDeg_gen, (hfin j).2.2.2, AddMonoidHom.sub_apply,
      AddMonoidHom.comp_apply, extendDeg_gen, add_sub_cancel_right]

end Recursion

/-- Composition with a quasi-isomorphism is bijective on homotopy classes of maps out of a
semifree module. -/
theorem homComp_bijective {p : homCycles V W 0} (hp : IsQuasiIsoMap p) (n : ℤ) :
    Function.Bijective
      (homComp (M := F.toDGModule) (add_zero n) (homClass p)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun f => ?_⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
    obtain ⟨b, hb, hdb⟩ := (homClass_eq_zero_iff _).1 hf
    obtain ⟨g, hg, h, -, hdg, -⟩ := exists_lift_homotopy (a := f) (fun _ => hp _) hb hdb
    exact (homClass_eq_zero_iff f).2 ⟨g, hg, hdg⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
    obtain ⟨g, hg, h, hh, hdg, hdh⟩ := exists_lift_homotopy (n := m) (a := 0) (fun _ => hp _) f.2.1
      (by rw [show homD F.toDGModule W (m + 1) f.1 = 0 from f.2.2]; exact (AddMonoidHom.comp_zero _).symm)
    refine ⟨homClass ⟨g, hg, hdg⟩, QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    exact AddSubgroup.mem_addSubgroupOf.2 ⟨h, hh, hdh⟩

end SemifreeModule

end DerivedGeometry
