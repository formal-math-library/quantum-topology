import Canon.DerivedGeometry.DG.TorAmplitude
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Tor amplitude, discrete modules and exact triangles

Over a connective commutative dg algebra `R` every discrete module is a direct summand of a
discrete algebra under `R`, the square-zero extension of `H₀(R)` by it.  So the amplitude of a
semifree module, defined with discrete algebras, is the range of degrees in which its tensor
products with the discrete modules have homology.  In a triangle two of the amplitudes bound the
third.

## Main results

* `DerivedGeometry.SemifreeModule.hasTorAmplitude_iff_discrete`: the amplitude by discrete modules;
* `DerivedGeometry.SemifreeModule.HasTorAmplitude.cone`, `target` and `source`: two out of three;
* `DerivedGeometry.SemifreeModule.hasTorAmplitude_iff_of_quasiIso`.
-/

universe u v

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.SemifreeModule

section Cone

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : SemifreeModule A}
  (f : M.toDGModule ⟶ N.toDGModule)

/-- The homology of a cone vanishes where that of both ends does. -/
theorem homologyVanishes_cone_of_ends {n : ℤ} (hM : M.toDGModule.HomologyVanishes (n - 1))
    (hN : N.toDGModule.HomologyVanishes n) : (cone f).toDGModule.HomologyVanishes n := by
  intro z hz
  obtain ⟨y, hy, x, hx, rfl⟩ := exists_eq_conePair f hz.1
  obtain ⟨h1, h2⟩ := conePair_injective
    (((extendD_conePair f y x).symm.trans hz.2).trans conePair_zero.symm)
  obtain ⟨x', hx', hdx'⟩ := hM (show x ∈ M.toDGModule.cycles (n - 1) from ⟨hx, neg_eq_zero.1 h2⟩)
  rw [sub_add_cancel] at hx'
  let p : M.basis →₀ A.carrier := x'
  have hp : extendD A M.differential p = x := hdx'
  have hfp : extendD A N.differential (combMap f p) = combMap f x :=
    (f.map_d x').symm.trans (congrArg f.toLinearMap hdx')
  have hc : extendD A N.differential (y + combMap f p) = 0 := by rw [map_add, hfp, h1]
  obtain ⟨w, hw, hdw⟩ := hN (show (y + combMap f p : N.basis →₀ A.carrier) ∈
    N.toDGModule.cycles n from ⟨add_mem hy (f.map_mem hx'), hc⟩)
  let w' : N.basis →₀ A.carrier := w
  have hw' : extendD A N.differential w' = y + combMap f p := hdw
  refine ⟨conePair w' (-p), conePair_mem f hw
    (by rw [add_sub_cancel_right]; exact neg_mem hx'), ?_⟩
  refine (extendD_conePair f _ _).trans (congrArg₂ conePair ?_ ?_)
  · rw [map_neg, hw', add_neg_cancel_right]
  · rw [map_neg, hp, neg_neg]

/-- The homology of the target vanishes where that of the source and of the cone does. -/
theorem homologyVanishes_target {n : ℤ} (hM : M.toDGModule.HomologyVanishes n)
    (hC : (cone f).toDGModule.HomologyVanishes n) : N.toDGModule.HomologyVanishes n := by
  intro y hy
  let b : N.basis →₀ A.carrier := y
  have hb : extendD A N.differential b = 0 := hy.2
  obtain ⟨z, hz, hdz⟩ := hC (show conePair b (0 : M.basis →₀ A.carrier) ∈
    (cone f).toDGModule.cycles n from ⟨conePair_mem f hy.1 (zero_mem _),
      (extendD_conePair f _ _).trans ((congrArg₂ conePair (by rw [hb, map_zero, add_zero])
        (by rw [map_zero, neg_zero])).trans conePair_zero)⟩)
  obtain ⟨y', hy', x', hx', rfl⟩ := exists_eq_conePair f hz
  obtain ⟨h1, h2⟩ := conePair_injective ((extendD_conePair f y' x').symm.trans hdz)
  rw [add_sub_cancel_right] at hx'
  obtain ⟨m, hm, hdm⟩ := hM (show x' ∈ M.toDGModule.cycles n from ⟨hx', neg_eq_zero.1 h2⟩)
  let p : M.basis →₀ A.carrier := m
  have hfp : extendD A N.differential (combMap f p) = combMap f x' :=
    (f.map_d m).symm.trans (congrArg f.toLinearMap hdm)
  exact ⟨(y' + combMap f p : N.basis →₀ A.carrier), add_mem hy' (f.map_mem hm),
    (map_add (extendD A N.differential) _ _).trans ((congrArg _ hfp).trans h1)⟩

/-- The homology of the source vanishes where that of the target does and that of the cone
vanishes one degree up. -/
theorem homologyVanishes_source {n : ℤ} (hN : N.toDGModule.HomologyVanishes n)
    (hC : (cone f).toDGModule.HomologyVanishes (n + 1)) : M.toDGModule.HomologyVanishes n := by
  intro x hx
  let a : M.basis →₀ A.carrier := x
  have ha : extendD A M.differential a = 0 := hx.2
  obtain ⟨w, hw, hdw⟩ := hN (show combMap f a ∈ N.toDGModule.cycles n from
    ⟨f.map_mem hx.1, (f.map_d x).symm.trans ((congrArg f.toLinearMap hx.2).trans (map_zero _))⟩)
  let c : N.basis →₀ A.carrier := w
  have hc : extendD A N.differential c = combMap f a := hdw
  obtain ⟨z, hz, hdz⟩ := hC (show conePair (-c) a ∈ (cone f).toDGModule.cycles (n + 1) from
    ⟨conePair_mem f (neg_mem hw) (by rw [add_sub_cancel_right]; exact hx.1),
      (extendD_conePair f _ _).trans ((congrArg₂ conePair (by rw [map_neg, hc, neg_add_cancel])
        (by rw [ha, neg_zero])).trans conePair_zero)⟩)
  obtain ⟨y', -, x', hx', rfl⟩ := exists_eq_conePair f hz
  obtain ⟨-, h2⟩ := conePair_injective ((extendD_conePair f y' x').symm.trans hdz)
  rw [add_sub_cancel_right] at hx'
  exact ⟨(-x' : M.basis →₀ A.carrier), neg_mem hx', (map_neg _ _).trans h2⟩

/-- The base change of a cone has the homology of the cone of the base change. -/
theorem homologyVanishes_baseChange_cone_iff {B : DGAlgCat.{u} k} (φ : A ⟶ B) {n : ℤ} :
    ((cone f).baseChange φ).toDGModule.HomologyVanishes n ↔
      (cone (baseChangeHom φ f)).toDGModule.HomologyVanishes n := by
  have e : extendD B ((cone f).baseChange φ).differential =
      extendD B (cone (baseChangeHom φ f)).differential :=
    congrArg (extendD B (ι := N.basis ⊕ M.basis)) (funext fun p => Finsupp.ext fun q =>
      (Finsupp.mapRange_apply (hf := map_zero φ.toAlgHom)).trans
        (coneDifferential_baseChangeHom f φ p q).symm)
  have he (x : N.basis ⊕ M.basis →₀ B.carrier) : ((cone f).baseChange φ).toDGModule.d x =
      (cone (baseChangeHom φ f)).toDGModule.d x :=
    congrArg (fun D : (N.basis ⊕ M.basis →₀ B.carrier) →+ (N.basis ⊕ M.basis →₀ B.carrier) => D x) e
  constructor
  · intro h x hx
    obtain ⟨y, hy, hd⟩ := h (show x ∈ ((cone f).baseChange φ).toDGModule.cycles n from
      ⟨hx.1, (he x).trans hx.2⟩)
    exact ⟨y, hy, (he y).symm.trans hd⟩
  · intro h x hx
    obtain ⟨y, hy, hd⟩ := h (show x ∈ (cone (baseChangeHom φ f)).toDGModule.cycles n from
      ⟨hx.1, (he x).symm.trans hx.2⟩)
    exact ⟨y, hy, (he y).trans hd⟩

end Cone

section Amplitude

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} {M N : SemifreeModule R.obj}
  (f : M.toDGModule ⟶ N.toDGModule) {a b : ℤ}

/-- The amplitude of a cone: that of the target, and that of the source moved up by one. -/
theorem HasTorAmplitude.cone (hM : M.HasTorAmplitude (a - 1) (b - 1))
    (hN : N.HasTorAmplitude a b) : (SemifreeModule.cone f).HasTorAmplitude a b :=
  fun B φ hB n hn => (homologyVanishes_baseChange_cone_iff f φ.hom).2 <|
    homologyVanishes_cone_of_ends _
      (hM B φ hB _ fun h => hn ⟨by have := h.1; omega, by have := h.2; omega⟩) (hN B φ hB n hn)

/-- The target of a map has the amplitude that the source and the cone share. -/
theorem HasTorAmplitude.target (hM : M.HasTorAmplitude a b)
    (hC : (SemifreeModule.cone f).HasTorAmplitude a b) : N.HasTorAmplitude a b :=
  fun B φ hB n hn => homologyVanishes_target (baseChangeHom φ.hom f) (hM B φ hB n hn)
    ((homologyVanishes_baseChange_cone_iff f φ.hom).1 (hC B φ hB n hn))

/-- The amplitude of the source of a map: that of the target, and that of the cone moved down by
one. -/
theorem HasTorAmplitude.source (hN : N.HasTorAmplitude a b)
    (hC : (SemifreeModule.cone f).HasTorAmplitude (a + 1) (b + 1)) : M.HasTorAmplitude a b :=
  fun B φ hB n hn => homologyVanishes_source (baseChangeHom φ.hom f) (hN B φ hB n hn)
    ((homologyVanishes_baseChange_cone_iff f φ.hom).1 (hC B φ hB _ fun h =>
      hn ⟨by have := h.1; omega, by have := h.2; omega⟩))

/-- Quasi-isomorphic semifree modules have the same amplitude. -/
theorem hasTorAmplitude_iff_of_quasiIso (hf : DGModule.quasiIsomorphisms R.obj f) :
    M.HasTorAmplitude a b ↔ N.HasTorAmplitude a b := by
  have hφ {B : CommDGAlgCat.{u} k} (φ : R ⟶ B) (n : ℤ) :
      (M.baseChange φ.hom).toDGModule.HomologyVanishes n ↔
        (N.baseChange φ.hom).toDGModule.HomologyVanishes n := by
    let g := baseChangeHom φ.hom f
    have h := quasiIsomorphisms_baseChangeHom f φ.hom hf n
    refine ⟨fun hM y hy => ?_, fun hN x hx => h.2 x hx (hN ⟨g.map_mem hx.1,
      (g.map_d x).symm.trans ((congrArg g.toLinearMap hx.2).trans (map_zero _))⟩)⟩
    obtain ⟨x, hx, hxy⟩ := h.1 y hy
    obtain ⟨z, hz, rfl⟩ := hM hx
    have hgz : g.toLinearMap ((M.baseChange φ.hom).toDGModule.d z) ∈
        (N.baseChange φ.hom).toDGModule.boundaries n :=
      ⟨g.toLinearMap z, g.map_mem hz, (g.map_d z).symm⟩
    exact (congrArg (· ∈ (N.baseChange φ.hom).toDGModule.boundaries n)
      (sub_sub_cancel (g.toLinearMap _) y)).mp (sub_mem hgz hxy)
  exact ⟨fun h B φ hB n hn => (hφ φ n).1 (h B φ hB n hn),
    fun h B φ hB n hn => (hφ φ n).2 (h B φ hB n hn)⟩

end Amplitude

section Discrete

open DGModule Twist

variable {k : Type u} [CommRing k] {R B : CommDGAlgCat.{u} k}

/-- The base change along a map `R → B` has the differential of the tensor product with `B`. -/
theorem baseChange_d_eq (φ : R ⟶ B) (M : SemifreeModule R.obj) (x : M.basis →₀ B.obj.carrier) :
    (M.baseChange φ.hom).toDGModule.d x =
      (((DGModule.self B.obj).restrictScalars φ.hom).tensorSemifree M).d x := by
  let K : (M.basis →₀ B.obj.carrier) →+ (M.basis →₀ B.obj.carrier) :=
    SemifreeModule.extendD B.obj (M.baseChange φ.hom).differential
  let L : (M.basis →₀ B.obj.carrier) →+ (M.basis →₀ B.obj.carrier) :=
    ((DGModule.self B.obj).restrictScalars φ.hom).tensorDiff M
  show K x = L x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i c =>
    induction c using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => rw [Finsupp.single_zero, map_zero, map_zero]
    | add a b ha hb => rw [Finsupp.single_add, map_add, map_add, ha, hb]
    | @homogeneous m c =>
      refine Eq.trans ?_ (tensorDiff_single
        (N := (DGModule.self B.obj).restrictScalars φ.hom) (F := M) i c.2).symm
      refine (SemifreeModule.extendD_single (A := B.obj) _ i c.1).trans ?_
      rw [twist_apply c.2]
      refine congrArg₂ (· + ·) rfl (Finsupp.ext fun j => ?_)
      show ((m.negOnePow : ℤ) • (c : B.obj.carrier)) * φ.hom.toAlgHom (M.differential i j) =
        (m.negOnePow : ℤ) • (φ.hom.toAlgHom (twistPow R.obj m (M.differential i j)) * c)
      rw [smul_mul_assoc]
      congr 1
      induction M.differential i j using DirectSum.Decomposition.inductionOn R.obj.deg with
      | zero => simp
      | add r s hr hs => simp only [map_add, mul_add, add_mul, hr, hs]
      | @homogeneous e r =>
        rw [twistPow_apply m r.2, map_zsmul, smul_mul_assoc, B.property c.2 (φ.hom.map_mem r.2)]

/-- The homology of the base change along a map `R → B` is that of the tensor product with `B`. -/
theorem homologyVanishes_baseChange_iff (φ : R ⟶ B) (M : SemifreeModule R.obj) (n : ℤ) :
    (M.baseChange φ.hom).toDGModule.HomologyVanishes n ↔
      (((DGModule.self B.obj).restrictScalars φ.hom).tensorSemifree M).HomologyVanishes n := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, e⟩ := h (show x ∈ (M.baseChange φ.hom).toDGModule.cycles n from
      ⟨hx.1, (baseChange_d_eq φ M x).trans hx.2⟩)
    exact ⟨y, hy, (baseChange_d_eq φ M y).symm.trans e⟩
  · intro h x hx
    obtain ⟨y, hy, e⟩ := h (show x ∈ (((DGModule.self B.obj).restrictScalars
      φ.hom).tensorSemifree M).cycles n from ⟨hx.1, (baseChange_d_eq φ M x).symm.trans hx.2⟩)
    exact ⟨y, hy, (baseChange_d_eq φ M y).trans e⟩

/-- A map of dg modules, tensored with a semifree module. -/
noncomputable def tensorSemifreeMap {N N' : DGModule R.obj} (g : N ⟶ N')
    (M : SemifreeModule R.obj) :
    N.tensorSemifree M ⟶ N'.tensorSemifree M :=
  have hg : g.toLinearMap.toAddMonoidHom ∈ gradedHom N N' 0 :=
    ⟨fun hx => by simpa using g.map_mem hx, fun _ x => by simp⟩
  { toLinearMap :=
      { toFun := tensorMap M g.toLinearMap.toAddMonoidHom
        map_add' := map_add _
        map_smul' := fun a (x : M.basis →₀ N.carrier) =>
          Finsupp.ext fun i => g.toLinearMap.map_smul a (x i) }
    map_mem := fun hx i => g.map_mem (hx i)
    map_d := fun x => by
      have h0 : homD N N' 0 g.toLinearMap.toAddMonoidHom = 0 := AddMonoidHom.ext fun y => by
        simp [homD_apply, g.map_d]
      have h := DFunLike.congr_fun (homD_tensorMap M hg) x
      rw [h0, homD_apply, Int.negOnePow_zero, Units.val_one, one_smul] at h
      exact (sub_eq_zero.1 (h.trans (Finsupp.ext fun i => rfl))).symm }

variable {N : DGModule R.obj} (hN : ∀ n ≠ 0, N.deg n = ⊥)

include hN in
/-- The elements of a discrete module are cycles of degree zero. -/
theorem mem_cycles_zero_of_discrete (x : N.carrier) : x ∈ N.cycles 0 := by
  have h0 (x : N.carrier) : x ∈ N.deg 0 :=
    N.induction_on x (zero_mem _) (fun n y hy => by
      by_cases hn : n = 0
      · exact hn ▸ hy
      · rw [hN n hn] at hy
        rw [AddSubgroup.mem_bot.1 hy]
        exact zero_mem _) fun y z hy hz => add_mem hy hz
  have h := N.d_mem (h0 x)
  rw [hN _ (by norm_num), AddSubgroup.mem_bot] at h
  exact ⟨h0 x, h⟩

/-- A discrete module maps to its homology in degree zero. -/
noncomputable def discreteHom : N.carrier →+ N.homology 0 :=
  (QuotientAddGroup.mk' ((N.boundaries 0).addSubgroupOf (N.cycles 0))).comp
    ((AddMonoidHom.id N.carrier).codRestrict (N.cycles 0) (mem_cycles_zero_of_discrete hN))

theorem discreteHom_bijective : Function.Bijective (discreteHom hN) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun c => ?_⟩
  · obtain ⟨y, -, e⟩ := (mk_eq_zero_iff ⟨x, mem_cycles_zero_of_discrete hN x⟩).1 hx
    exact e.symm.trans (mem_cycles_zero_of_discrete hN y).2
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact ⟨x.1, rfl⟩

/-- Over a connective algebra the action on a discrete module is through `H₀`. -/
theorem discreteHom_smul (hR : ∀ n : ℤ, n < 0 → ∀ a ∈ R.obj.deg n, a = 0) (a : R.obj.carrier)
    (x : N.carrier) :
    discreteHom hN (a • x) = (toHomologyAlgebra hR).hom.toAlgHom a • discreteHom hN x := by
  rw [toHomologyAlgebra_apply]
  have h : a • x = (zeroPartHom hR a).1 • x := by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add a b ha hb => rw [add_smul, ha, hb, map_add, ← add_smul]; rfl
    | @homogeneous n a =>
      by_cases hn : n = 0
      · subst hn
        exact congrArg (· • x) (DirectSum.decompose_of_mem_same R.obj.deg a.2).symm
      · have h1 := N.smul_mem a.2 (mem_cycles_zero_of_discrete hN x).1
        rw [add_zero, hN n hn, AddSubgroup.mem_bot] at h1
        rw [h1]
        exact (((congrArg (· • x) (DirectSum.decompose_of_mem_ne R.obj.deg a.2 hn))).trans
          (zero_smul _ x)).symm
  rw [h]
  rfl

/-- Over a connective algebra a discrete module is a direct summand of a discrete algebra, the
square-zero extension of `H₀` by the module. -/
theorem exists_algebra_retract (hR : ∀ n : ℤ, n < 0 → ∀ a ∈ R.obj.deg n, a = 0)
    (hN : ∀ n ≠ 0, N.deg n = ⊥) :
    ∃ (B : CommDGAlgCat.{u} k) (φ : R ⟶ B)
      (i : N ⟶ (DGModule.self B.obj).restrictScalars φ.hom)
      (p : (DGModule.self B.obj).restrictScalars φ.hom ⟶ N),
      (∀ n ≠ 0, B.obj.deg n = ⊥) ∧ i ≫ p = 𝟙 N := by
  let H := N.homology 0
  let e : N.carrier ≃+ H := AddEquiv.ofBijective (discreteHom hN) (discreteHom_bijective hN)
  let _ : Module R.zeroHomologyᵐᵒᵖ H :=
    Module.compHom H ((RingHom.id R.zeroHomology).fromOpposite mul_comm)
  have : IsCentralScalar R.zeroHomology H := ⟨fun _ _ => rfl⟩
  let A := TrivSqZeroExt R.zeroHomology H
  let _ : Algebra k A :=
    ((TrivSqZeroExt.inlHom R.zeroHomology H).comp (algebraMap k R.zeroHomology)).toAlgebra
  let g : R.zeroHomology →ₐ[k] A := ⟨TrivSqZeroExt.inlHom R.zeroHomology H, fun _ => rfl⟩
  let φ : R ⟶ ofAlgebra k A := toHomologyAlgebra hR ≫ ofAlgebraMap g
  refine ⟨ofAlgebra k A, φ, ⟨⟨⟨fun x => (TrivSqZeroExt.inr (e x) : A), fun x y => ?_⟩,
    fun a x => ?_⟩, fun {n x} hx => ?_, fun x => ?_⟩,
    ⟨⟨⟨fun b => e.symm (TrivSqZeroExt.snd (show A from b)), fun x y => ?_⟩, fun a x => ?_⟩,
      fun {n x} hx => ?_, fun x => ?_⟩, fun n hn => ?_, ?_⟩
  · exact (congrArg TrivSqZeroExt.inr (map_add e x y)).trans (TrivSqZeroExt.inr_add _ _ _)
  · show (TrivSqZeroExt.inr (e (a • x)) : A) =
      TrivSqZeroExt.inl ((toHomologyAlgebra hR).hom.toAlgHom a) * TrivSqZeroExt.inr (e x)
    rw [TrivSqZeroExt.inl_mul_inr]
    exact congrArg TrivSqZeroExt.inr (discreteHom_smul hN hR a x)
  · by_cases hn : n = 0
    · subst hn
      exact mem_degreeZeroDeg_zero (k := k) (A := A) _
    · rw [hN n hn, AddSubgroup.mem_bot] at hx
      subst hx
      refine (congrArg (· ∈ degreeZeroDeg k A n) ?_).mpr (zero_mem (degreeZeroDeg k A n))
      exact (congrArg TrivSqZeroExt.inr (map_zero e)).trans (TrivSqZeroExt.inr_zero _)
  · refine Eq.trans ?_ ((congrArg TrivSqZeroExt.inr (map_zero e)).trans
      (TrivSqZeroExt.inr_zero _))
    exact congrArg (fun y => (TrivSqZeroExt.inr (e y) : A)) (mem_cycles_zero_of_discrete hN x).2
  · exact map_add e.symm _ _
  · refine e.injective ?_
    refine (e.apply_symm_apply _).trans (Eq.trans ?_ (discreteHom_smul hN hR a _).symm)
    refine Eq.trans ?_ (congrArg ((toHomologyAlgebra hR).hom.toAlgHom a • ·)
      (e.apply_symm_apply (TrivSqZeroExt.snd (show A from x))).symm)
    exact congrArg TrivSqZeroExt.snd (TrivSqZeroExt.inl_mul_eq_smul _ (show A from x))
  · by_cases hn : n = 0
    · subst hn
      exact (mem_cycles_zero_of_discrete hN _).1
    · obtain rfl : (show A from x) = 0 := eq_zero_of_mem_degreeZeroDeg (k := k) hn hx
      exact (congrArg (· ∈ N.deg n) (map_zero e.symm)).mpr (zero_mem _)
  · refine Eq.trans ?_ (mem_cycles_zero_of_discrete hN _).2.symm
    exact map_zero e.symm
  · simp [degreeZeroDeg, hn]
  · exact DGModule.hom_ext fun x => e.symm_apply_apply x

/-- **Over a connective algebra the amplitude of a semifree module is seen on the discrete
modules**: it lies in `[a, b]` when the tensor product with every dg module in degree zero has
homology in degrees from `a` to `b` only. -/
theorem hasTorAmplitude_iff_discrete (hR : ∀ n : ℤ, n < 0 → ∀ a ∈ R.obj.deg n, a = 0)
    (M : SemifreeModule R.obj) (a b : ℤ) :
    M.HasTorAmplitude a b ↔ ∀ N : DGModule R.obj, (∀ n ≠ 0, N.deg n = ⊥) →
      ∀ n ∉ Set.Icc a b, (N.tensorSemifree M).HomologyVanishes n := by
  refine ⟨fun h N hN n hn x hx => ?_, fun h B φ hB n hn =>
    (homologyVanishes_baseChange_iff φ M n).2 (h _ (fun m hm => ?_) n hn)⟩
  · obtain ⟨B, φ, i, p, hB, hip⟩ := exists_algebra_retract hR hN
    obtain ⟨y, hy, e⟩ := (homologyVanishes_baseChange_iff φ M n).1 (h B φ hB n hn)
      (cyclesMap (tensorSemifreeMap i M) n ⟨x, hx⟩).2
    refine ⟨(tensorSemifreeMap p M).toLinearMap y, (tensorSemifreeMap p M).map_mem hy, ?_⟩
    refine ((tensorSemifreeMap p M).map_d y).symm.trans
      ((congrArg (tensorSemifreeMap p M).toLinearMap e).trans ?_)
    exact Finsupp.ext fun j => congrArg (fun g : N ⟶ N => g.toLinearMap
      ((show M.basis →₀ N.carrier from x) j)) hip
  · exact congrArg Submodule.toAddSubgroup (hB m hm)

end Discrete

end DerivedGeometry.SemifreeModule
