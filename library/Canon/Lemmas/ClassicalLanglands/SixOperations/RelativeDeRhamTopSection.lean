import Canon.Lemmas.ClassicalLanglands.DerivedTensor.CyclicRightIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamTop
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamTopCocycle
import Canon.Lemmas.LanglandsStatement.Semipurity.FreeOnOpen

/-!
# The generator of the top cohomology of the homomorphisms out of a presented bimodule

Let `T` be presented on `U` by a section `e` with relations commuting sections `a` that are regular
on the right, and `I` an injective resolution. The cocycle of the unit section over `U` is a
homomorphism out of `T`, whose class is a section of the bimodule `H^d Hom(T, I R)` over the whole
of `U`: it generates from the right, its annihilator on germs is the right ideal of the `a`, and
a section moving `e` by a section commuting with the `a` moves it by the same section.

## Main results

* `SheafRightQuotient.exists_topSection`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient DerivedTensor

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U : Opens X}
  {d : ℕ} {T : RelativeBimodule (𝟙 X) R.obj R'.obj} {e : T.carrier.obj (op U)}
  {a : Fin d → R.obj.obj (op U)}

/-- The germ of the value at `e`, over an open inside `U`. -/
theorem homEvalGerm_germ_le (N : SheafOfModules.{u} R) {W : Opens X} (hW : W ≤ U) {y : X}
    (hy : y ∈ W) (φ : (T.sheafHom.obj N).val.obj (op W)) :
    homEvalGerm T e (hW hy) N (stalkGerm (T.sheafHom.obj N) W y hy φ) =
      stalkGerm N W y hy (homEval T e N hW φ) := by
  refine (homEvalGerm_germ (hW hy) N hy φ).trans ?_
  let φ' : T.homSections N.val W := φ
  let Z : RelativeBimodule.Inside (𝟙 X) W := ⟨W, le_rfl⟩
  let Z' : RelativeBimodule.Inside (𝟙 X) W := ⟨W ⊓ U, inf_le_left⟩
  change stalkGerm N (W ⊓ U) y _
      (φ'.1 Z' (T.res (homOfLE (inf_le_right : W ⊓ U ≤ U)) e)) = _
  have h := φ'.2 Z Z' (homOfLE inf_le_left) (T.res (homOfLE hW) e)
  rw [bimoduleRes_res] at h
  exact (congrArg _ h).trans (TopCat.Presheaf.germ_res_apply N.val.presheaf
    (homOfLE (inf_le_left : W ⊓ U ≤ W)) y ⟨hy, hW hy⟩ _)

/-- Restriction of a homomorphism restricts its value at `e`. -/
theorem homEval_homRestrict (N : SheafOfModules.{u} R) {W : Opens X} (hW : W ≤ U)
    (φ : (T.sheafHom.obj N).val.obj (op U)) :
    homEval T e N hW (sectRes (T.sheafHom.obj N) hW φ) =
      sectRes N hW (homEval T e N le_rfl φ) := by
  let φ' : T.homSections N.val U := φ
  let Z : RelativeBimodule.Inside (𝟙 X) U := ⟨U, le_rfl⟩
  let Z' : RelativeBimodule.Inside (𝟙 X) U := ⟨W, hW⟩
  change φ'.1 Z' (T.res (homOfLE hW) e) = _
  refine Eq.trans ?_ (φ'.2 Z Z' (homOfLE hW) (T.res (homOfLE le_rfl) e))
  exact congrArg (φ'.1 Z') (bimoduleRes_res le_rfl hW e).symm

/-- If `s` moves `e` by `b`, then it multiplies the values at `e` by `b`. -/
theorem homEval_smul (N : SheafOfModules.{u} R) {W : Opens X} (hW : W ≤ U)
    {s : R'.obj.obj (op W)} {b : R.obj.obj (op W)}
    (h : T.rightMul s (T.res (homOfLE hW) e) = b • T.res (homOfLE hW) e)
    (φ : (T.sheafHom.obj N).val.obj (op W)) :
    homEval T e N hW (s • φ) = b • homEval T e N hW φ := by
  let φ' : T.homSections N.val W := φ
  let Z : RelativeBimodule.Inside (𝟙 X) W := ⟨W, le_rfl⟩
  change φ'.1 Z (T.rightMul s (T.res (homOfLE hW) e)) = b • φ'.1 Z (T.res (homOfLE hW) e)
  rw [h]
  exact (φ'.1 Z).map_smul b _

section

variable (hT : IsPresentedBy T e a) (hc : ∀ i i', Commute (a i) (a i'))
  (hreg : IsLocallyRightRegular R a)

/-- For a section `m` over `U` there is a cycle of `Hom(T, J)` over `U` whose translates by the
sections moving `e` have the classes of the multiples of `m`. -/
theorem exists_topCycle {J : CochainComplex (SheafOfModules.{u} R) ℤ}
    (hJ : ∀ q, Injective (J.X q)) {M : SheafOfModules.{u} R}
    (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj M ⟶ J)
    [QuasiIso ε] (m : M.val.obj (op U)) :
    ∃ w : (((T.sheafHom.mapHomologicalComplex _).obj J).cycles (d : ℤ)).val.obj (op U),
      ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (s : R'.obj.obj (op W)) (b : R.obj.obj (op W)),
        (∀ l, Commute b (resElts R a hW l)) →
        T.rightMul s (T.res (homOfLE hW) e) = b • T.res (homOfLE hW) e →
        ∀ (y : X) (hy : y ∈ W), CochainComplex.IsClassOf (killedComplex R a (hW hy) J d) d
          ((hT.homStalkComplexIso (hW hy) J).hom.f d ((stalkAb R' y).map
            (((T.sheafHom.mapHomologicalComplex _).obj J).iCycles (d : ℤ))
              (stalkGerm (((T.sheafHom.mapHomologicalComplex _).obj J).cycles (d : ℤ)) W y hy
                (s • sectRes _ hW w))))
          (stalkTopMap R a hc hreg (hW hy) J ε hJ (stalkGerm M W y hy (b • sectRes M hW m))) := by
  let K := (T.sheafHom.mapHomologicalComplex _).obj J
  obtain ⟨z, hz, hdz, hcls⟩ := exists_topCocycle R hc hreg hJ ε m d le_rfl
  obtain ⟨φ₀, hφ₀⟩ := hT.exists_homEval_eq (J.X (d : ℤ)) le_rfl
    ((mem_killedSections _ le_rfl).2 fun l ↦ hz l l.2)
  let φ : (K.X (d : ℤ)).val.obj (op U) := φ₀
  have hd : (freeOnEquiv U (K.X (d : ℤ))).symm φ ≫ K.d d ((d : ℤ) + 1) = 0 := by
    refine (freeOnEquiv U _).injective ?_
    rw [freeOnEquiv_comp, AddEquiv.apply_symm_apply, map_zero]
    refine hT.injective_homEval _ le_rfl (Eq.trans ?_ (map_zero _).symm)
    exact (congrArg (fun x ↦ (J.d d ((d : ℤ) + 1)).val.app (op U) x) hφ₀).trans (hdz _)
  let k := K.liftCycles ((freeOnEquiv U (K.X (d : ℤ))).symm φ) ((d : ℤ) + 1) (by simp) hd
  let w := freeOnEquiv U (K.cycles (d : ℤ)) k
  have hw : (K.iCycles (d : ℤ)).val.app (op U) w = φ := by
    rw [← freeOnEquiv_comp, HomologicalComplex.liftCycles_i, AddEquiv.apply_symm_apply]
  refine ⟨w, fun W hW s b hb hs y hy ↦ ?_⟩
  have hbz : ∀ l : Fin d, l.1 < d →
      resElts R a hW l • b • sectRes (J.X (d : ℤ)) hW z = 0 :=
    fun l hl ↦ by rw [smul_commute_smul R _ hW l (hb l), hz l hl, map_zero, smul_zero]
  refine (congrArg (fun z ↦ CochainComplex.IsClassOf (killedComplex R a (hW hy) J d) d z _)
    ?_).mpr (hcls hW b hb hbz y hy)
  rw [stalkAb_map_stalkGerm]
  refine Subtype.ext ((homEvalGerm_germ_le _ hW hy _).trans (congrArg (stalkGerm _ W y hy) ?_))
  refine (congrArg (homEval T e (J.X (d : ℤ)) hW)
    (app_smul_sectRes R' (K.iCycles (d : ℤ)) hW s w)).trans ?_
  rw [hw]
  refine (homEval_smul _ hW hs _).trans (congrArg (b • ·) ?_)
  exact (homEval_homRestrict _ hW φ).trans (congrArg _ hφ₀)

variable {Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R'} [Θ.Additive]
  (hΘ : IsStalkLocalAlong (𝟙 X) Θ)

/-- The right action of the bimodule of `Θ` on the germs of the classes. -/
theorem stalkGerm_rightMul {W : Opens X} {y : X} (hy : y ∈ W)
    {p : ∀ M, (stalkAb R y).obj M ⟶ (stalkAb R' y).obj (Θ.obj M)}
    (hp : ∀ ⦃M N⦄ (g : M ⟶ N), (stalkAb R y).map g ≫ p N = p M ≫ (stalkAb R' y).map (Θ.map g))
    (t : (Θ.obj (SheafOfModules.unit R)).val.obj (op W)) (r : R.obj.obj (op W))
    (ht : stalkGerm (Θ.obj (SheafOfModules.unit R)) W y hy t =
      p _ (stalkGerm (SheafOfModules.unit R) W y hy (1 : R.obj.obj (op W)))) :
    stalkGerm (Θ.obj (SheafOfModules.unit R)) W y hy (hΘ.isLocalAlong.bimodule.rightMul r t) =
      p _ (stalkGerm (SheafOfModules.unit R) W y hy r) := by
  let M : SheafOfModules.{u} R := SheafOfModules.unit R
  let u' := (extendFromOpenUnit W R).app M
  have hnat : ∀ {M N : SheafOfModules.{u} R} (g : M ⟶ N) (t : (stalkAb R y).obj M),
      (stalkAb R' y).map (Θ.map g) (p M t) = p N ((stalkAb R y).map g t) :=
    fun g t ↦ (ConcreteCategory.congr_hom (hp g) t).symm
  apply (hΘ u' y (bijective_stalkAb_map_of_app u'
    (fun _ hW' ↦ bijective_extendFromOpenUnit_app hW') hy)).1
  refine (stalkAb_map_stalkGerm (Θ.map u') W y hy _).trans ?_
  refine (congrArg _ (hΘ.isLocalAlong.unitEquiv_sectionEval (U := W) (V := W) le_rfl
    (M := M) r t)).trans ?_
  refine (stalkAb_map_stalkGerm (Θ.map (sectionMul (M := M) r)) W y hy _).symm.trans ?_
  refine (congrArg _ (stalkAb_map_stalkGerm (Θ.map u') W y hy t).symm).trans ?_
  refine (congrArg _ ((congrArg _ ht).trans (hnat u' _))).trans ?_
  refine (hnat (sectionMul (M := M) r) _).trans ?_
  refine Eq.trans ?_ (hnat u' _).symm
  refine congrArg _ ?_
  refine ((congrArg _ (stalkAb_map_stalkGerm u' W y hy _)).trans
    (stalkAb_map_stalkGerm (sectionMul (M := M) r) W y hy _)).trans
      (Eq.trans (congrArg _ ?_) (stalkAb_map_stalkGerm u' W y hy _).symm)
  change R.obj.map (homOfLE inf_le_right).op (1 : R.obj.obj (op W)) *
      R.obj.map (homOfLE (inf_le_left : W ⊓ W ≤ W)).op r =
    R.obj.map (homOfLE inf_le_right).op r
  rw [map_one, one_mul]

/-- A section of the bimodule of `Θ` whose translates have the germs `p b` generates it, and the
kernel of `p` is its annihilator. -/
theorem isRightGeneratedBy_of_stalkGerm
    {p : ∀ ⦃y : X⦄, y ∈ U → ∀ M, (stalkAb R y).obj M ⟶ (stalkAb R' y).obj (Θ.obj M)}
    (hs : ∀ ⦃y⦄ (hy : y ∈ U) M, Function.Surjective (p hy M))
    (hker : ∀ ⦃y⦄ (hy : y ∈ U) M, (p hy M).hom.ker =
      ⨆ l : {l : Fin d // l.1 < d}, (stalkSMul R a hy M l).range)
    (hnat : ∀ ⦃y⦄ (hy : y ∈ U) ⦃M N⦄ (g : M ⟶ N),
      (stalkAb R y).map g ≫ p hy N = p hy M ≫ (stalkAb R' y).map (Θ.map g))
    {v : (Θ.obj (SheafOfModules.unit R)).val.obj (op U)}
    (hv : ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (s : R'.obj.obj (op W)) (b : R.obj.obj (op W)),
      (∀ l, Commute b (resElts R a hW l)) →
      T.rightMul s (T.res (homOfLE hW) e) = b • T.res (homOfLE hW) e →
      ∀ (y : X) (hy : y ∈ W), stalkGerm (Θ.obj (SheafOfModules.unit R)) W y hy
          (s • sectRes (Θ.obj (SheafOfModules.unit R)) hW v) =
        p (hW hy) (SheafOfModules.unit R) (stalkGerm (SheafOfModules.unit R) W y hy b)) :
    hΘ.isLocalAlong.bimodule.IsRightGeneratedBy v ∧
    (∀ ⦃W : Opens X⦄ (hW : W ≤ U) (r : R.obj.obj (op W)) (y : X) (hy : y ∈ W),
      moduleGerm hΘ.isLocalAlong.bimodule.carrier W y hy
          (hΘ.isLocalAlong.bimodule.rightMul r
            (hΘ.isLocalAlong.bimodule.res (homOfLE hW) v)) = 0 ↔
        stalkGerm (SheafOfModules.unit R) W y hy r ∈ ⨆ l : {l : Fin d // l.1 < d},
          (stalkSMul R a (hW hy) (SheafOfModules.unit R) l).range) ∧
    (∀ ⦃W : Opens X⦄ (hW : W ≤ U) (s : R'.obj.obj (op W)) (b : R.obj.obj (op W)),
      (∀ l, Commute b (resElts R a hW l)) →
      T.rightMul s (T.res (homOfLE hW) e) = b • T.res (homOfLE hW) e →
      s • hΘ.isLocalAlong.bimodule.res (homOfLE hW) v =
        hΘ.isLocalAlong.bimodule.rightMul b (hΘ.isLocalAlong.bimodule.res (homOfLE hW) v)) := by
  let B := hΘ.isLocalAlong.bimodule
  let N := Θ.obj (SheafOfModules.unit R)
  have hmul : ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (r : R.obj.obj (op W)) (y : X) (hy : y ∈ W),
      stalkGerm N W y hy (B.rightMul r (B.res (homOfLE hW) v)) =
        p (hW hy) (SheafOfModules.unit R) (stalkGerm (SheafOfModules.unit R) W y hy r) :=
    fun W hW r y hy ↦ by
    refine stalkGerm_rightMul hΘ hy (hnat (hW hy)) _ r ?_
    have := hv hW 1 1 (fun l ↦ Commute.one_left _) (by
      rw [one_smul, RelativeBimodule.rightMul, MulOpposite.op_one, map_one]
      rfl) y hy
    rwa [one_smul] at this
  refine ⟨fun W hW t y hy ↦ ?_, fun W hW r y hy ↦ ?_, fun W hW s b hb hs ↦ ?_⟩
  · obtain ⟨α, hα⟩ := hs (hW hy) (SheafOfModules.unit R) (stalkGerm N W y hy t)
    obtain ⟨W₁, hy₁, r, rfl⟩ := exists_stalkGerm_eq α
    have hy₂ : y ∈ W ⊓ W₁ := ⟨hy, hy₁⟩
    have e₁ := hmul (inf_le_left.trans hW) (resRing R (inf_le_right : W ⊓ W₁ ≤ W₁) r) y hy₂
    rw [show stalkGerm (SheafOfModules.unit R) (W ⊓ W₁) y hy₂
        (resRing R (inf_le_right : W ⊓ W₁ ≤ W₁) r) =
      stalkGerm (SheafOfModules.unit R) W₁ y hy₁ r from
        TopCat.Presheaf.germ_res_apply (SheafOfModules.unit R).val.presheaf
          (homOfLE inf_le_right) y hy₂ r, hα] at e₁
    obtain ⟨W', hy', i, j, he⟩ := TopCat.Presheaf.germ_eq N.val.presheaf y hy₂ hy _ t e₁
    refine ⟨W', j.le, hy', R.obj.map i.op (resRing R inf_le_right r), ?_⟩
    refine Eq.trans ?_ he
    refine Eq.trans ?_ (B.res_rightMul i.le _ _).symm
    exact congrArg _ (RelativeBimodule.res_comp _ _ _ _)
  · rw [← hker (hW hy), AddMonoidHom.mem_ker]
    exact Eq.congr_left (hmul hW r y hy)
  · exact TopCat.Presheaf.section_ext
      (⟨N.val.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) W _ _ fun y hy ↦
        (hv hW s b hb hs y hy).trans (hmul hW b y hy).symm

end

variable {I : SheafOfModules.{u} R ⥤ CochainComplex (SheafOfModules.{u} R) ℤ}
  (η : HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0 ⟶ I)
  [∀ M, QuasiIso (η.app M)] (hI : ∀ M q, Injective ((I.obj M).X q))
  (hT : IsPresentedBy T e a) (hc : ∀ i i', Commute (a i) (a i'))
  (hreg : IsLocallyRightRegular R a)
  (h : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)),
    IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧ IsLocallyRightRegular R a)

include hT hc hreg in
/-- **The generator of `H^d Hom(T, I R)`.** -/
theorem exists_topSection : ∃ v : (topBimodule η hI h).carrier.obj (op U),
    (topBimodule η hI h).IsRightGeneratedBy v ∧
    (∀ ⦃W : Opens X⦄ (hW : W ≤ U) (r : R.obj.obj (op W)) (y : X) (hy : y ∈ W),
      moduleGerm (topBimodule η hI h).carrier W y hy
          ((topBimodule η hI h).rightMul r ((topBimodule η hI h).res (homOfLE hW) v)) = 0 ↔
        stalkGerm (SheafOfModules.unit R) W y hy r ∈ ⨆ l : {l : Fin d // l.1 < d},
          (stalkSMul R a (hW hy) (SheafOfModules.unit R) l).range) ∧
    (∀ ⦃W : Opens X⦄ (hW : W ≤ U) (s : R'.obj.obj (op W)) (b : R.obj.obj (op W)),
      (∀ l, Commute b (resElts R a hW l)) →
      T.rightMul s (T.res (homOfLE hW) e) = b • T.res (homOfLE hW) e →
      s • (topBimodule η hI h).res (homOfLE hW) v =
        (topBimodule η hI h).rightMul b ((topBimodule η hI h).res (homOfLE hW) v)) := by
  have := topFunctor_additive η hI h
  obtain ⟨π, hπ⟩ := exists_topStalkMap (T := T) (d := d) η hI
  choose p hs hker hnat hp using fun (y : X) (hy : y ∈ U) ↦ hπ hy hT hc hreg
  obtain ⟨w, hw⟩ := exists_topCycle hT hc hreg (hI (SheafOfModules.unit R))
    (η.app (SheafOfModules.unit R)) (1 : R.obj.obj (op U))
  refine ⟨(π (SheafOfModules.unit R)).val.app (op U) w,
    isRightGeneratedBy_of_stalkGerm (isStalkLocalAlong_topFunctor η hI h) hs hker hnat
      fun W hW s b hb hs y hy ↦ ?_⟩
  refine (congrArg (stalkGerm _ W y hy)
    (app_smul_sectRes R' (π (SheafOfModules.unit R)) hW s w).symm).trans
    ((stalkAb_map_stalkGerm (π (SheafOfModules.unit R)) W y hy _).symm.trans
      ((hp y (hW hy) _ _ _ (hw hW s b hb hs y hy)).trans (congrArg _ (congrArg _ ?_))))
  exact (congrArg (b * ·) (map_one (R.obj.map (homOfLE hW).op).hom)).trans (mul_one b)

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
