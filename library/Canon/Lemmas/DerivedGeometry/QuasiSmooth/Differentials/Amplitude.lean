import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The linear complex of an algebra with perfect differentials

If the differentials of a semifree algebra have a perfect resolution of Tor amplitude `[0, 1]`,
its linear complex with coefficients in any module over `H₀` is exact in degrees at least two,
and over a Noetherian `H₀` the homology of the linear complex is finitely generated.

* `DerivedGeometry.FreeGenerators.exists_linearDWith_eq`: exactness above degree one;
* `DerivedGeometry.FreeGenerators.exists_finset_linearD`: finitely generated homology.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry.FreeGenerators

open DGModule DG

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- Outside the amplitude of a resolution the base changes of the differentials are exact. -/
theorem homologyVanishes_baseChange {a b : ℤ} {Q : SemifreeModule A.obj}
    (hQ : IsSemifreeResolution Q (differentials A)) (hamp : Q.HasTorAmplitude a b)
    (B : CommDGAlgCat.{u} k) (φ : A ⟶ B) (hB : ∀ n ≠ 0, B.obj.deg n = ⊥) {n : ℤ}
    (hn : n ∉ Set.Icc a b) :
    (G.differentialsModule.baseChange φ.hom).toDGModule.HomologyVanishes n := by
  obtain ⟨p, hp, g, hg, h, hh, e⟩ := G.exists_retraction_of_resolution hQ
  exact SemifreeModule.homologyVanishes_baseChange_of_retraction φ.hom hp hg hh e (hamp B φ hB n hn)

include G in
/-- All resolutions of the differentials have the same Tor amplitude. -/
theorem hasTorAmplitude_of_resolution {a b : ℤ} {Q F : SemifreeModule A.obj}
    (hQ : IsSemifreeResolution Q (differentials A)) (hamp : Q.HasTorAmplitude a b)
    (hF : IsSemifreeResolution F (differentials A)) : F.HasTorAmplitude a b := fun B φ hB n hn => by
  obtain ⟨-, -, g, hg, -, p, hp, h, hh, e⟩ := G.exists_homotopyInverse_of_resolution hF
  exact SemifreeModule.homologyVanishes_baseChange_of_retraction φ.hom hg hp hh e
    (G.homologyVanishes_baseChange hQ hamp B φ hB hn)

/-- **Exactness of the linear complex above degree one**, with coefficients in any module. -/
theorem exists_linearDWith_eq {Q : SemifreeModule A.obj}
    (hQ : IsSemifreeResolution Q (differentials A)) (hamp : Q.HasTorAmplitude 0 1)
    (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] {d : ℕ} (hd : 2 ≤ d)
    (z : G.Index →₀ N) (hz : ∀ i, G.degree i ≠ d → z i = 0) (hzd : G.linearDWith N z = 0) :
    ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z := by
  let : Module A.zeroHomologyᵐᵒᵖ N :=
    Module.compHom N ((RingHom.id A.zeroHomology).fromOpposite mul_comm)
  have : IsCentralScalar A.zeroHomology N := ⟨fun _ _ => rfl⟩
  let : Module k N := Module.compHom N (algebraMap k A.zeroHomology)
  let : Module kᵐᵒᵖ N := Module.compHom N ((RingHom.id k).fromOpposite mul_comm)
  have : IsCentralScalar k N := ⟨fun _ _ => rfl⟩
  have : IsScalarTower k A.zeroHomology N :=
    ⟨fun c h x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have : IsScalarTower k A.zeroHomologyᵐᵒᵖ N := ⟨fun c h x => smul_assoc c h.unop x⟩
  let S := TrivSqZeroExt A.zeroHomology N
  let χ : A.zeroHomology →ₐ[k] S :=
    { TrivSqZeroExt.inlHom A.zeroHomology N with
      commutes' := fun c => (TrivSqZeroExt.algebraMap_eq_inl' k A.zeroHomology N c).symm }
  let snd' : (G.Index →₀ S) →+ (G.Index →₀ N) :=
    Finsupp.mapRange.addMonoidHom (TrivSqZeroExt.sndHom A.zeroHomology N).toAddMonoidHom
  have hsnd' : ∀ x i, snd' x i = (x i).snd := fun x i => rfl
  have hsnd : ∀ x : G.Index →₀ S, snd' (G.discreteD χ x) = G.linearDWith N (snd' x) := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy]
    | single i s =>
      ext j
      rw [hsnd', discreteD_single,
        show snd' (Finsupp.single i s) = Finsupp.single i s.snd from
          Finsupp.mapRange_single (hf := map_zero _) ..,
        linearDWith_single]
      show TrivSqZeroExt.snd (R := A.zeroHomology) (M := N)
        (s * TrivSqZeroExt.inl (G.linearPart (A.obj.d (G.gen i)) j)) = _
      refine (TrivSqZeroExt.snd_mul (R := A.zeroHomology) (M := N) s _).trans ?_
      rw [TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, smul_zero, zero_add, op_smul_eq_smul]
  have hfst : ∀ x : G.Index →₀ S, (∀ j, (x j).fst = 0) → ∀ j, (G.discreteD χ x j).fst = 0 := by
    intro x hx j
    rw [← x.sum_single, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply,
      TrivSqZeroExt.fst_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [discreteD_single, TrivSqZeroExt.fst_mul, hx, zero_mul]
  let zc : G.Index →₀ S := z.mapRange TrivSqZeroExt.inr (TrivSqZeroExt.inr_zero _)
  have hzc : snd' zc = z :=
    Finsupp.ext fun i => TrivSqZeroExt.snd_inr A.zeroHomology (z i)
  have hcyc : G.discreteD χ zc = 0 := Finsupp.ext fun j => TrivSqZeroExt.ext (R := A.zeroHomology) (M := N)
    (hfst zc (fun i => TrivSqZeroExt.fst_inr A.zeroHomology (z i)) j) (by
      have h := DFunLike.congr_fun (hsnd zc) j
      rw [hzc, hzd] at h
      exact h)
  obtain ⟨(w : G.Index →₀ S), hw, hwz⟩ := G.homologyVanishes_baseChange hQ hamp (ofAlgebra k S) (G.pointHom χ)
    (fun n hn => by simp [degreeZeroDeg, hn])
    (show (d : ℤ) ∉ Set.Icc (0 : ℤ) 1 from fun h => by have := h.2; omega) (x := zc)
    ⟨(G.degSubgroup_baseChange_iff χ d zc).2 fun i hi => by
      simp [zc, hz i (fun e => hi (by rw [e]))], hcyc⟩
  refine ⟨snd' w, fun i hi => ?_, ?_⟩
  · rw [hsnd', (G.degSubgroup_baseChange_iff χ (d + 1) w).1 hw i (by omega)]
    rfl
  · rw [← hsnd, ← hzc]
    exact congrArg snd' hwz

/-- **Finitely generated homology of the linear complex**: in each degree finitely many cycles
generate the cycles up to boundaries. -/
theorem exists_finset_linearD [IsNoetherianRing A.zeroHomology] {Q : SemifreeModule A.obj}
    (hQ : IsSemifreeResolution Q (differentials A)) (hfin : Q.IsRetractOfFinite) (n : ℕ) :
    ∃ s : Finset G.LinearModule,
      (∀ x ∈ s, (∀ i, G.degree i ≠ n → x i = 0) ∧ G.linearD x = 0) ∧
        ∀ z : G.LinearModule, (∀ i, G.degree i ≠ n → z i = 0) → G.linearD z = 0 →
          ∃ w : G.LinearModule, (∀ i, G.degree i ≠ n + 1 → w i = 0) ∧
            z - G.linearD w ∈ Submodule.span A.zeroHomology (s : Set G.LinearModule) := by
  classical
  obtain ⟨p, hp, g, hg, h, hh, e⟩ := G.exists_retraction_of_resolution hQ
  obtain ⟨P, hPfin, i, hi, r, hr, hri⟩ := hfin
  obtain ⟨l, hl, hle⟩ := hri
  rw [zero_add] at hl hle
  let H := A.zeroHomology
  let φ := G.pointHom (AlgHom.id k H)
  let δ : (P.basis →₀ H) →+ (P.basis →₀ H) := (P.baseChange φ.hom).toDGModule.d
  have htw : ∀ a : H, Twist.twist (ofAlgebra k H).obj a = a := fun a => by
    rw [Twist.twist_apply (show a ∈ (ofAlgebra k H).obj.deg 0 from mem_degreeZeroDeg_zero a)]
    simp
  have hδ : ∀ (a : H) (x : P.basis →₀ H), δ (a • x) = a • δ x := fun a x => by
    refine (SemifreeModule.extendD_smul (A := (ofAlgebra k H).obj) _ a x).trans ?_
    rw [htw, show (ofAlgebra k H).obj.d a = 0 from rfl, zero_smul, zero_add]
    rfl
  let K : Submodule H (P.basis →₀ H) :=
    { carrier := {x | x ∈ (P.baseChange φ.hom).degSubgroup n ∧ δ x = 0}
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨zero_mem _, map_zero δ⟩
      smul_mem' := fun a x hx => ⟨by
        have h := (P.baseChange φ.hom).toDGModule.smul_mem
          (show a ∈ (ofAlgebra k H).obj.deg 0 from mem_degreeZeroDeg_zero a) hx.1
        rwa [zero_add] at h, by rw [hδ, hx.2, smul_zero]⟩ }
  obtain ⟨s₀, hs₀⟩ := IsNoetherian.noetherian K
  -- from the finite module to the linear complex
  let Bp : homCycles (Q.baseChange φ.hom).toDGModule
      (G.differentialsModule.baseChange φ.hom).toDGModule 0 :=
    ⟨_, SemifreeModule.homBaseChange_mem_homCycles φ.hom hp⟩
  let Br : homCycles (P.baseChange φ.hom).toDGModule (Q.baseChange φ.hom).toDGModule 0 :=
    ⟨_, SemifreeModule.homBaseChange_mem_homCycles φ.hom hr⟩
  let Bi : homCycles (Q.baseChange φ.hom).toDGModule (P.baseChange φ.hom).toDGModule 0 :=
    ⟨_, SemifreeModule.homBaseChange_mem_homCycles φ.hom hi⟩
  let Bg : homCycles (G.differentialsModule.baseChange φ.hom).toDGModule
      (Q.baseChange φ.hom).toDGModule 0 :=
    ⟨_, SemifreeModule.homBaseChange_mem_homCycles φ.hom hg⟩
  let T : (P.basis →₀ H) →ₗ[H] G.LinearModule :=
    { toFun := fun x => Bp.1 (Br.1 x)
      map_add' := fun x y => (congrArg Bp.1 (map_add Br.1 x y)).trans (map_add Bp.1 _ _)
      map_smul' := fun a x =>
        (congrArg Bp.1 (map_smul_eq Br a x)).trans (map_smul_eq Bp a (Br.1 x)) }
  have hD : ∀ x, G.discreteD (AlgHom.id k H) x = G.linearD x := fun x => by
    rw [← G.linearDWith_self]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single l a =>
      ext j
      rw [discreteD_single, linearDWith_single, AlgHom.id_apply, smul_eq_mul, mul_comm]
  have hdeg : ∀ (m : ℕ) (x : G.LinearModule),
      x ∈ (G.differentialsModule.baseChange φ.hom).degSubgroup m ↔
        ∀ i, G.degree i ≠ m → x i = 0 := fun m x =>
    (G.degSubgroup_baseChange_iff (AlgHom.id k H) m x).trans
      (forall_congr' fun i => by rw [ne_eq, Int.natCast_inj])
  refine ⟨s₀.image T, fun x hx => ?_, fun z hz hzd => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have hyK : y ∈ K := hs₀ ▸ Submodule.subset_span hy
    refine ⟨(hdeg n _).1 (homCycles_zero_mem Bp (homCycles_zero_mem Br hyK.1)), ?_⟩
    rw [← hD]
    refine (homCycles_zero_d Bp _).symm.trans ?_
    refine (congrArg Bp.1 (homCycles_zero_d Br y).symm).trans ?_
    exact (congrArg (fun t => Bp.1 (Br.1 t)) hyK.2).trans
      ((congrArg Bp.1 (map_zero Br.1)).trans (map_zero Bp.1))
  · let z' : (G.differentialsModule.baseChange φ.hom).toDGModule.carrier := z
    have hzc : z' ∈ (G.differentialsModule.baseChange φ.hom).toDGModule.cycles n :=
      ⟨(hdeg n z).2 hz, (hD z).trans hzd⟩
    have hgz : (Q.baseChange φ.hom).toDGModule.d (Bg.1 z') = 0 :=
      (homCycles_zero_d Bg z').symm.trans ((congrArg Bg.1 hzc.2).trans (map_zero Bg.1))
    have hxK : Bi.1 (Bg.1 z') ∈ K :=
      ⟨homCycles_zero_mem Bi (homCycles_zero_mem Bg hzc.1),
        (homCycles_zero_d Bi _).symm.trans ((congrArg Bi.1 hgz).trans (map_zero Bi.1))⟩
    -- the two homotopies
    let L : (Q.baseChange φ.hom).toDGModule.carrier →+ (Q.baseChange φ.hom).toDGModule.carrier :=
      SemifreeModule.homBaseChange (F := Q) (G := Q) φ.hom 1 (-l)
    let M : (G.differentialsModule.baseChange φ.hom).toDGModule.carrier →+
        (G.differentialsModule.baseChange φ.hom).toDGModule.carrier :=
      SemifreeModule.homBaseChange (F := G.differentialsModule) (G := G.differentialsModule)
        φ.hom 1 h
    have e₁ : Br.1 (Bi.1 (Bg.1 z')) - Bg.1 z' = (Q.baseChange φ.hom).toDGModule.d (L (Bg.1 z')) := by
      have hneg : homD Q.toDGModule Q.toDGModule 1 (-l) =
          r.comp i - AddMonoidHom.id Q.toDGModule.carrier := by
        rw [map_neg, hle, neg_sub]
      have key : Br.1 (Bi.1 (Bg.1 z')) - Bg.1 z' = (Q.baseChange φ.hom).toDGModule.d (L (Bg.1 z')) -
          ((1 : ℤ).negOnePow : ℤ) • L ((Q.baseChange φ.hom).toDGModule.d (Bg.1 z')) :=
        SemifreeModule.homBaseChange_comp_sub_id φ.hom hr (neg_mem hl) hneg (Bg.1 z')
      rwa [hgz, map_zero, smul_zero, sub_zero] at key
    have e₂ : Bp.1 (Bg.1 z') - z' =
        (G.differentialsModule.baseChange φ.hom).toDGModule.d (M z') := by
      have key : Bp.1 (Bg.1 z') - z' = (G.differentialsModule.baseChange φ.hom).toDGModule.d (M z') -
          ((1 : ℤ).negOnePow : ℤ) • M ((G.differentialsModule.baseChange φ.hom).toDGModule.d z') :=
        SemifreeModule.homBaseChange_comp_sub_id φ.hom hp hh e z'
      rwa [show (G.differentialsModule.baseChange φ.hom).toDGModule.d z' = 0 from hzc.2,
        map_zero, smul_zero, sub_zero] at key
    let w : G.LinearModule := Bp.1 (L (Bg.1 z')) + M z'
    have hw : w ∈ (G.differentialsModule.baseChange φ.hom).degSubgroup (n + 1 : ℕ) := by
      rw [Nat.cast_succ]
      exact add_mem (homCycles_zero_mem Bp
        ((SemifreeModule.homBaseChange_mem (neg_mem hl)).1 (homCycles_zero_mem Bg hzc.1)))
          ((SemifreeModule.homBaseChange_mem hh).1 hzc.1)
    refine ⟨-w, fun j hj => by simp [(hdeg (n + 1) w).1 hw j hj], ?_⟩
    have key : G.linearD w = T (Bi.1 (Bg.1 z')) - z := by
      rw [← hD]
      refine ((map_add (G.differentialsModule.baseChange φ.hom).toDGModule.d _ _).trans
        (congrArg₂ (· + ·) ((homCycles_zero_d Bp _).symm.trans
          ((congrArg Bp.1 e₁.symm).trans (map_sub Bp.1 _ _))) e₂.symm)).trans ?_
      exact sub_add_sub_cancel (G := (G.differentialsModule.baseChange φ.hom).toDGModule.carrier)
        _ _ _
    rw [map_neg, sub_neg_eq_add, key, add_sub_cancel]
    rw [Finset.coe_image, ← Submodule.map_span, hs₀]
    exact ⟨_, hxK, rfl⟩

end DerivedGeometry.FreeGenerators
