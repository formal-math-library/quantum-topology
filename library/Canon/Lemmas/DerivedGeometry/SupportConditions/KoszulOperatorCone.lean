import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartSupport
import Canon.Lemmas.DerivedGeometry.SupportConditions.ConeResolution
import Canon.Lemmas.DerivedGeometry.SupportConditions.HomogeneousSubmodule
import Canon.Lemmas.DerivedGeometry.SupportConditions.KilledClosed
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulResolved

/-!
# Cones of realised functions on resolved Koszul duals

Let a function `f` of weight `p` on the singularities be realised on Koszul duals by multiplication
with a homogeneous polynomial `g`.  If `X` resolves the Koszul dual of a module killed by `Z`, the
cone of the operator of `f` on `X` is built from resolutions of those killed by `Z` and `g`: where
`g` is injective the cone resolves the cokernel, and in general one divides by the kernel.

## Main results

* `DerivedGeometry.SupportConditions.IsKoszulResolved.prop_operatorCone`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

open DGModule (quasiIsomorphisms homClass homCycleOfHom homComp homCycles homId homHomology)

namespace SemifreeModule.IsCofibreClosed

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {Q : SemifreeModule A → Prop}
  (hQ : IsCofibreClosed Q)
include hQ

/-- The cone of a map between members is a member. -/
theorem prop_cone {L N : SemifreeModule A} (f : L.toDGModule ⟶ N.toDGModule) (hL : Q L)
    (hN : Q N) : Q (cone f) := by
  obtain ⟨K, h, _, hdeg, hδ, h', _, _, _, r, -, -, hr, p, e, hq⟩ := exists_cylinder_ends f
  exact hQ.quotient hq hL ((hQ.quasiIso r hr).2 hN)

end SemifreeModule.IsCofibreClosed

namespace SupportConditions

open SemifreeModule PolyGrading

variable {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}
  {R : CommDGAlgCat.{u} k} (ρ : R.obj ⟶ (exteriorDG k C (Fin n → C)).obj)

/-- The function `f` is realised on Koszul duals by multiplication with `g`. -/
def IsRealisedOnDuals [Fact (IsSemifree R)] (f : DG.SingularityRing R) (p : ℕ)
    (g : MvPolynomial (Fin n) C) : Prop :=
  ∀ {N : Type u} [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
    [IsScalarTower C (MvPolynomial (Fin n) C) N] (G : PolyGrading C n N)
    {F : SemifreeModule R.obj}
    (q : homCycles F.toDGModule ((G.koszulDual k).restrictScalars ρ) 0),
    DGModule.IsQuasiIsoMap q → ∀ Φ : homCycles ((G.koszulDual k).restrictScalars ρ)
      ((G.koszulDual k).restrictScalars ρ) (-2 * p),
      (∀ η : Finset (Fin n) → N, Φ.1 η = fun s => g • η s) → IsRealised q f (homClass Φ)

variable {ρ} {N : Type u} [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
  [IsScalarTower C (MvPolynomial (Fin n) C) N] {G : PolyGrading C n N}
  {g : MvPolynomial (Fin n) C} {p : ℕ}

theorem lsmul_mem_shift (hg : g.IsHomogeneous p) :
    ∀ m, ∀ v ∈ (G.shift (-2 * p : ℤ)).piece m,
      LinearMap.lsmul (MvPolynomial (Fin n) C) N g v ∈ G.piece m := fun m v hv => by
  have h := G.smul_mem_piece hg (show v ∈ G.piece (m - -2 * p) from hv)
  rwa [show m - -2 * (p : ℤ) - 2 * p = m by ring] at h

variable (ρ G) in
/-- Multiplication by `g` as a cycle of degree `-2p`. -/
theorem exists_mulCycle (hg : g.IsHomogeneous p) :
    ∃ Φ : homCycles ((G.koszulDual k).restrictScalars ρ) ((G.koszulDual k).restrictScalars ρ)
      (-2 * p), ∀ η : Finset (Fin n) → N, Φ.1 η = fun s => g • η s := by
  let φ := DGModule.restrictHom ρ (koszulDualMap (G := G.shift (-2 * p : ℤ)) k _ (lsmul_mem_shift hg))
  refine ⟨⟨φ.toLinearMap.toAddMonoidHom, ⟨fun {m x} hx => ?_, fun {e a} _ x => ?_⟩, ?_⟩,
    fun η => rfl⟩
  · refine φ.map_mem (show x ∈ (((G.shift (-2 * p : ℤ)).koszulDual k).restrictScalars ρ).deg
      (m + -2 * p) from ?_)
    intro s
    have h := hx s
    show _ ∈ G.piece _
    rwa [show m + -2 * (p : ℤ) + s.card - -2 * p = m + s.card by ring]
  · rw [Int.negOnePow_even _ ⟨-(p * e), by ring⟩, Units.val_one, one_smul]
    exact φ.toLinearMap.map_smul a x
  · refine AddMonoidHom.ext fun (x : Finset (Fin n) → N) => ?_
    show ((G.koszulDual k).restrictScalars ρ).d (φ.toLinearMap x) -
      ((-2 * p : ℤ).negOnePow : ℤ) • φ.toLinearMap
        (((G.koszulDual k).restrictScalars ρ).d x) = 0
    rw [Int.negOnePow_even _ ⟨-(p : ℤ), by ring⟩, Units.val_one, one_smul, sub_eq_zero]
    exact (φ.map_d x).symm

/-- The shift by an even amount of a resolution, with the operator of `f` over the
multiplication. -/
theorem exists_shift_resolution [Fact (IsSemifree R)] {f : DG.SingularityRing R}
    (hg : g.IsHomogeneous p) (hreal : IsRealisedOnDuals ρ f p g) {X : SemifreeModule R.obj}
    (q : X.toDGModule ⟶ (G.koszulDual k).restrictScalars ρ) (hq : quasiIsomorphisms R.obj q)
    (ΦX : homCycles X.toDGModule X.toDGModule (-2 * p))
    (hact : f • DirectSum.of (fun m => homHomology X.toDGModule X.toDGModule m) 0
      (homId X.toDGModule) = DirectSum.of _ (-2 * p : ℤ) (homClass ΦX)) :
    ∃ a : (X.shift (-2 * p)).toDGModule ⟶
        ((G.shift (-2 * p : ℤ)).koszulDual k).restrictScalars ρ,
      quasiIsomorphisms R.obj a ∧
        homClass (homCycleOfHom (X.operatorMap ΦX ≫ q)) = homClass (homCycleOfHom
          (a ≫ DGModule.restrictHom ρ
            (koszulDualMap (G := G.shift (-2 * p : ℤ)) k _ (lsmul_mem_shift hg)))) := by
  obtain ⟨ΦM, hΦM⟩ := exists_mulCycle ρ G hg
  have heven : ((-2 * p : ℤ)).negOnePow = 1 := Int.negOnePow_even _ ⟨-(p : ℤ), by ring⟩
  have hsus : ∀ x : X.basis →₀ R.obj.carrier, X.suspend (-2 * p : ℤ) x = x := fun x => by
    ext j
    show Twist.twistPow R.obj (-2 * p : ℤ) (x j) = x j
    rw [Twist.twistPow, if_pos ⟨-(p : ℤ), by ring⟩, AddMonoidHom.id_apply]
  let v : X.basis → (((G.shift (-2 * p : ℤ)).koszulDual k).restrictScalars ρ).carrier :=
    fun j => q.toLinearMap (X.gen j).val
  let a : (X.shift (-2 * p)).toDGModule ⟶
      ((G.shift (-2 * p : ℤ)).koszulDual k).restrictScalars ρ := (X.shift (-2 * p)).lift v
    (fun j s => by
      have h : q.toLinearMap (X.gen j).val ∈ ((G.koszulDual k).restrictScalars ρ).deg
          (X.degree j) := q.map_mem (X.gen_mem j)
      have h' := h s
      show _ ∈ G.piece _
      rwa [show (X.shift (-2 * p)).degree j + (s.card : ℤ) - -2 * p = X.degree j + s.card by
        show X.degree j + -2 * (p : ℤ) + _ - _ = _; ring])
    fun j => by
      refine (X.d_apply_gen q j).trans ?_
      show _ = Finsupp.linearCombination R.obj.carrier v
        (((-2 * p : ℤ).negOnePow : ℤ) • X.suspend (-2 * p : ℤ) (X.differential j))
      rw [heven, Units.val_one, one_smul, hsus]
      rfl
  have ha : ∀ x : X.basis →₀ R.obj.carrier, a.toLinearMap x = q.toLinearMap x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => exact (map_zero a.toLinearMap).trans (map_zero q.toLinearMap).symm
    | add x y hx hy =>
      exact (map_add a.toLinearMap x y).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add q.toLinearMap x y).symm)
    | single j c =>
      rw [← Finsupp.smul_single_one]
      refine (a.toLinearMap.map_smul c ((X.shift (-2 * p)).gen j).val).trans ?_
      refine Eq.trans ?_ (q.toLinearMap.map_smul c (X.gen j).val).symm
      exact congrArg _ ((X.shift (-2 * p)).lift_gen v _ _ j)
  have hdeg : ∀ (m : ℤ) (x : X.basis →₀ R.obj.carrier),
      x ∈ (X.shift (-2 * p)).degSubgroup (m + -2 * p) ↔ x ∈ X.degSubgroup m := fun m x =>
    forall_congr' fun j => by
      show x j ∈ R.obj.deg _ ↔ _
      rw [show m + -2 * (p : ℤ) - (X.shift (-2 * p)).degree j = m - X.degree j by
        show _ - (X.degree j + -2 * (p : ℤ)) = _; ring]
  have hd : ∀ x : X.basis →₀ R.obj.carrier,
      (X.shift (-2 * p)).toDGModule.d x = X.toDGModule.d x := fun x => by
    have h : ∀ x, SemifreeModule.extendD R.obj (X.shiftDifferential (-2 * p : ℤ)) x =
        SemifreeModule.extendD R.obj X.differential x := by
      intro x
      refine congrArg (fun δ => SemifreeModule.extendD R.obj δ x) (funext fun j => ?_)
      show ((-2 * p : ℤ).negOnePow : ℤ) • X.suspend (-2 * p : ℤ) (X.differential j) = _
      rw [heven, Units.val_one, one_smul, hsus]
    exact h x
  have hqa : quasiIsomorphisms R.obj a := fun l => by
    obtain ⟨m, rfl⟩ : ∃ m, l = m + -2 * p := ⟨l + 2 * p, by ring⟩
    have hM : ∀ (m : ℤ) (η : Finset (Fin n) → N),
        η ∈ (((G.shift (-2 * p : ℤ)).koszulDual k).restrictScalars ρ).deg (m + -2 * p) ↔
          η ∈ ((G.koszulDual k).restrictScalars ρ).deg m := fun m η => forall_congr' fun s => by
      show _ ∈ G.piece _ ↔ _
      rw [show m + -2 * (p : ℤ) + s.card - -2 * p = m + s.card by ring]
    have e : m + -2 * (p : ℤ) + 1 = m + 1 + -2 * p := by ring
    refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
    · obtain ⟨x, hx, w, hw, hwx⟩ := (hq m).1 y ⟨(hM m y).1 hy.1, hy.2⟩
      refine ⟨x, ⟨(hdeg m x).2 hx.1, (hd x).trans hx.2⟩, w, ?_, ?_⟩
      · rw [e]
        exact (hM (m + 1) w).2 hw
      · rw [show a.toLinearMap x = q.toLinearMap x from ha x]
        exact hwx
    · obtain ⟨w, hw, hwx⟩ := hb
      rw [e] at hw
      rw [show a.toLinearMap x = q.toLinearMap x from ha x] at hwx
      obtain ⟨u, hu, hux⟩ := (hq m).2 x ⟨(hdeg m x).1 hx.1, (hd x).symm.trans hx.2⟩
        ⟨w, (hM (m + 1) w).1 hw, hwx⟩
      exact ⟨u, by rw [e]; exact (hdeg (m + 1) u).2 hu, (hd u).trans hux⟩
  let ι : homCycles (X.shift (-2 * p)).toDGModule X.toDGModule (2 * p) :=
    ⟨AddMonoidHom.id (X.basis →₀ R.obj.carrier),
      ⟨fun {m} (x : X.basis →₀ R.obj.carrier) hx => (hdeg (m + 2 * p) x).1 (by
          rw [show m + 2 * (p : ℤ) + -2 * p = m by ring]; exact hx),
        fun {e c} _ x => by
          rw [Int.negOnePow_even _ ⟨(p : ℤ) * e, by ring⟩, Units.val_one, one_smul]
          rfl⟩,
      AddMonoidHom.ext fun (x : X.basis →₀ R.obj.carrier) => by
        show (show X.basis →₀ R.obj.carrier from X.toDGModule.d x) -
          ((2 * p : ℤ).negOnePow : ℤ) •
            (show X.basis →₀ R.obj.carrier from (X.shift (-2 * p)).toDGModule.d x) = 0
        rw [Int.negOnePow_even _ ⟨(p : ℤ), by ring⟩, Units.val_one, one_smul, sub_eq_zero]
        exact (hd x).symm⟩
  have hop : ∀ x : X.basis →₀ R.obj.carrier, (X.operatorMap ΦX).toLinearMap x = ΦX.1 x :=
    fun x => by
      induction x using Finsupp.induction_linear with
      | zero => exact (map_zero (X.operatorMap ΦX).toLinearMap).trans (map_zero ΦX.1).symm
      | add x y hx hy =>
        exact (map_add (X.operatorMap ΦX).toLinearMap x y).trans ((congrArg₂ (· + ·) hx hy).trans
          (map_add ΦX.1 x y).symm)
      | single j c =>
        rw [← Finsupp.smul_single_one]
        refine ((X.operatorMap ΦX).toLinearMap.map_smul c _).trans ?_
        refine Eq.trans ?_ (DGModule.map_smul_twist ΦX.2.1 c (X.gen j).val).symm
        rw [Twist.twistPow, if_pos ⟨-(p : ℤ), by ring⟩, AddMonoidHom.id_apply]
        exact congrArg (c • ·) (operatorMap_gen X ΦX j)
  refine ⟨a, hqa, ?_⟩
  have hr := hreal G (homCycleOfHom q)
    (DGModule.isQuasiIsoMap_of_homology _ (fun l => (hq l).1) fun l => (hq l).2) ΦM hΦM 0
    (-2 * p) (zero_add _) (homId X.toDGModule)
  rw [hact, totalPostcomp_of] at hr
  have hc := congrArg (fun z => homComp (show 2 * (p : ℤ) + -2 * p = 0 by ring) z (homClass ι))
    (DirectSum.of_injective
      (β := fun m => homHomology X.toDGModule ((G.koszulDual k).restrictScalars ρ) m) _ hr)
  rw [show homId X.toDGModule = homClass (homCycleOfHom (𝟙 X.toDGModule)) from
      congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))] at hc
  simp only [DGModule.homComp_homClass] at hc
  refine Eq.trans ?_ (hc.trans ?_) <;>
    refine congrArg homClass (Subtype.ext (AddMonoidHom.ext fun (x : X.basis →₀ R.obj.carrier) => ?_))
  · exact congrArg q.toLinearMap (hop x)
  · exact (hΦM (q.toLinearMap x)).trans
      (congrArg (fun η : Finset (Fin n) → N => fun s => g • η s) (ha x).symm)

namespace IsKoszulResolved

/-- **The cone of a realised function on a resolved Koszul dual is built from resolved Koszul
duals of modules killed by the polynomial as well.** -/
theorem prop_operatorCone [Fact (IsSemifree R)] [IsNoetherianRing C] {f : DG.SingularityRing R}
    {d : ℤ} (hg : g.IsHomogeneous p) (hd : d = -2 * (p : ℤ)) (hreal : IsRealisedOnDuals ρ f p g)
    {Φ : ∀ F : SemifreeModule R.obj, F.toDGModule.carrier →+ F.toDGModule.carrier}
    (hΦ : ∀ F, Φ F ∈ homCycles F.toDGModule F.toDGModule d) (hs : IsStrictFamily Φ)
    (hact : ∀ F : SemifreeModule R.obj,
      f • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
        (homId F.toDGModule) = DirectSum.of _ d (homClass ⟨Φ F, hΦ F⟩))
    {Z : Set (MvPolynomial (Fin n) C)} {Q : SemifreeModule R.obj → Prop} (hQ : IsCofibreClosed Q)
    (hG : ∀ X, IsKoszulResolved ρ (insert g Z) X → Q X) {X : SemifreeModule R.obj}
    (hX : IsKoszulResolved ρ Z X) : Q (cone (X.operatorMap ⟨Φ X, hΦ X⟩)) := by
  subst hd
  suffices key : ∀ (J : ℕ) (N : Type u) (_ : AddCommGroup N) (_ : Module C N)
      (_ : Module (MvPolynomial (Fin n) C) N) (_ : IsScalarTower C (MvPolynomial (Fin n) C) N)
      (G : PolyGrading C n N), Module.Finite (MvPolynomial (Fin n) C) N →
      (∀ z ∈ Z, ∀ v : N, z • v = 0) → (∀ v : N, g ^ (J + 1) • v = 0 → g ^ J • v = 0) →
      ∀ (X : SemifreeModule R.obj) (q : X.toDGModule ⟶ (G.koszulDual k).restrictScalars ρ),
      quasiIsomorphisms R.obj q → Q (cone (X.operatorMap ⟨Φ X, hΦ X⟩)) by
    obtain ⟨N, i₁, i₂, i₃, i₄, G, q, hN, hZ, hq⟩ := hX
    let chain : ℕ →o Submodule (MvPolynomial (Fin n) C) N :=
      ⟨fun i => LinearMap.ker (LinearMap.lsmul (MvPolynomial (Fin n) C) N (g ^ i)),
        monotone_nat_of_le_succ fun i v (hv : g ^ i • v = 0) => LinearMap.mem_ker.2 (by
          rw [LinearMap.lsmul_apply, pow_succ', mul_smul, hv, smul_zero])⟩
    obtain ⟨J, hJ⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance :
      IsNoetherian (MvPolynomial (Fin n) C) N) chain
    exact key J N i₁ i₂ i₃ i₄ G hN hZ
      (fun v hv => (SetLike.ext_iff.1 (hJ (J + 1) (Nat.le_succ J)) v).2 hv) X q hq
  intro J
  induction J with
  | zero =>
    intro N _ _ _ _ G hN hZ hinj X q hq
    let φ := LinearMap.lsmul (MvPolynomial (Fin n) C) N g
    have hφ := lsmul_mem_shift (G := G) hg
    have hφinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun v hv => by
      simpa using hinj v (by simpa [φ] using hv)
    have hP : G.IsHomogeneous (LinearMap.range φ) :=
      (isHomogeneous_ker_range (G := G.shift (-2 * p : ℤ)) (G' := G) (d := 0) φ
        fun m v hv => by rw [add_zero]; exact hφ m v hv).2
    have hψ : ∀ m, ∀ v ∈ G.piece m, (LinearMap.range φ).mkQ v ∈ hP.quotient.piece m :=
      fun m v hv => ⟨v, hv, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := koszulDualMap_shortExact (G := G.shift (-2 * p : ℤ)) k hφ hψ hφinj
      (LinearMap.exact_map_mkQ_range φ) (LinearMap.range φ).mkQ_surjective
    obtain ⟨P, c, hc⟩ := DGModule.exists_semifree_resolution
      ((hP.quotient.koszulDual k).restrictScalars ρ)
    obtain ⟨a, ha, hfab⟩ := exists_shift_resolution hg hreal q hq ⟨Φ X, hΦ X⟩ (hact X)
    refine hQ.cone_of_shortExact (A' := ((G.shift (-2 * p : ℤ)).koszulDual k).restrictScalars ρ)
      (φ := DGModule.restrictHom ρ (koszulDualMap k φ hφ))
      (ψ := DGModule.restrictHom ρ (koszulDualMap k _ hψ)) h₁ ?_ h₃ h₄ _ ha hq
      hc.quasiIsomorphisms hfab (hG P ⟨_, inferInstance, inferInstance, inferInstance,
        inferInstance, hP.quotient, c, inferInstance, ?_, hc.quasiIsomorphisms⟩)
    · ext x : 1
      exact congrArg (fun t : (G.shift (-2 * p : ℤ)).koszulDual k ⟶ hP.quotient.koszulDual k =>
        t.toLinearMap x) h₂
    · rintro z (rfl | hz) v
      all_goals obtain ⟨v, rfl⟩ := (LinearMap.range φ).mkQ_surjective v
      · rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨v, rfl⟩
      · rw [← map_smul, hZ z hz, map_zero]
  | succ J ih =>
    intro N _ _ _ _ G hN hZ hJ X q hq
    have : IsNoetherian (MvPolynomial (Fin n) C) N := inferInstance
    let φ := LinearMap.lsmul (MvPolynomial (Fin n) C) N g
    have hP : G.IsHomogeneous (LinearMap.ker φ) :=
      (isHomogeneous_ker_range (G := G) (G' := G) (d := -2 * (p : ℤ)) φ fun m v hv => by
        rw [show m + -2 * (p : ℤ) = m - 2 * p by ring]
        exact G.smul_mem_piece hg hv).1
    have hι : ∀ m, ∀ v ∈ hP.sub.piece m, (LinearMap.ker φ).subtype v ∈ G.piece m :=
      fun m v hv => hv
    have hπ : ∀ m, ∀ v ∈ G.piece m, (LinearMap.ker φ).mkQ v ∈ hP.quotient.piece m :=
      fun m v hv => ⟨v, hv, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := koszulDualMap_shortExact k hι hπ Subtype.val_injective
      (LinearMap.exact_subtype_mkQ _) (LinearMap.ker φ).mkQ_surjective
    obtain ⟨L, a, ha⟩ := DGModule.exists_semifree_resolution
      ((hP.sub.koszulDual k).restrictScalars ρ)
    obtain ⟨P, c, hc⟩ := DGModule.exists_semifree_resolution
      ((hP.quotient.koszulDual k).restrictScalars ρ)
    have hL : IsKoszulResolved ρ (insert g Z) L := by
      refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, hP.sub, a,
        inferInstance, ?_, ha.quasiIsomorphisms⟩
      rintro z (rfl | hz) v
      · exact Subtype.ext v.2
      · exact Subtype.ext (hZ z hz v.1)
    refine ((isCofibreClosed_coneLocus hΦ hs hQ).of_shortExact
      (f := DGModule.restrictHom ρ (koszulDualMap k _ hι))
      (g := DGModule.restrictHom ρ (koszulDualMap k _ hπ)) h₁ ?_ h₃ h₄ ha.quasiIsomorphisms hq
      hc.quasiIsomorphisms).2.1 (hQ.prop_cone _ (hG _ (hL.shift _)) (hG _ hL))
      (ih _ inferInstance inferInstance inferInstance inferInstance hP.quotient inferInstance
        (fun z hz v => ?_) (fun v hv => ?_) P c hc.quasiIsomorphisms)
    · ext x : 1
      exact congrArg (fun t : hP.sub.koszulDual k ⟶ hP.quotient.koszulDual k => t.toLinearMap x) h₂
    · obtain ⟨v, rfl⟩ := (LinearMap.ker φ).mkQ_surjective v
      rw [← map_smul, hZ z hz, map_zero]
    · obtain ⟨v, rfl⟩ := (LinearMap.ker φ).mkQ_surjective v
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker,
        LinearMap.lsmul_apply, ← mul_smul, ← pow_succ'] at hv ⊢
      exact hJ v hv

end IsKoszulResolved

end SupportConditions

end DerivedGeometry
