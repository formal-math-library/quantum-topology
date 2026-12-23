/-
External products of twisted modules.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistInverse
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPullback

/-!
# External products of twisted modules

The sums of all weight parts of a module and of its twist are the same, so for `a + b = c` the
external product of `M{a}` and `N{b}` is the external product of `M` and `N` twisted by `c`.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.externalProductTwistIso`
* `AlgebraicGeometry.GradedRingDiagram.twistExternalProductIso`,
  `AlgebraicGeometry.GradedRingDiagram.externalProductTwistRightIso`
-/

open CategoryTheory CategoryTheory.Linear TensorProduct LaurentCoaction DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- All sections of a twisted module, as all sections of the module. -/
def shiftTot (a : ℤ) (M : X.Modules) (U : P) : Tot ((X.twist a).obj M) U →ₗ[ℂ] Tot M U :=
  DirectSum.toModule ℂ ℤ _ fun d => totOf M U (d - a)

theorem shiftTot_totOf (a : ℤ) (M : X.Modules) (U : P) (d : ℤ)
    (x : M.obj.obj (⟨U, d - a⟩ : X.Site)) :
    shiftTot a M U (totOf ((X.twist a).obj M) U d x) = totOf M U (d - a) x :=
  DirectSum.toModule_lof ℂ (φ := fun d => totOf M U (d - a)) d x

theorem bijective_shiftTot (a : ℤ) (M : X.Modules) (U : P) :
    Function.Bijective (shiftTot a M U) :=
  DirectSum.bijective_toModule_lof_comp (R := ℂ)
    (M := fun d : ℤ => M.obj.obj (⟨U, d - a⟩ : X.Site))
    (N := fun d : ℤ => M.obj.obj (⟨U, d⟩ : X.Site)) (fun d => d - a)
    ⟨sub_left_injective, fun e => ⟨e + a, add_sub_cancel_right e a⟩⟩
    (fun _ => LinearMap.id) fun _ => Function.bijective_id

/-- The sum of the weights does not see a twist for the action of the functions. -/
theorem shiftTot_act (a : ℤ) (M : X.Modules) (U : P) (f : X.ring U)
    (t : Tot ((X.twist a).obj M) U) :
    shiftTot a M U (act ((X.twist a).obj M) U f t) = act M U f (shiftTot a M U t) := by
  induction f using piece_induction with
  | hadd f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | hpiece i f hf =>
    induction t using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | of d x =>
      let u : (⟨U, d⟩ : X.Site) ⟶ ⟨U, d + i⟩ :=
        Site.homMk le_rfl (show f ∈ X.piece U (d + i - d) by rwa [add_sub_cancel_left])
      let v : (⟨U, d - a⟩ : X.Site) ⟶ ⟨U, d + i - a⟩ :=
        Site.homMk le_rfl (show f ∈ X.piece U (d + i - a - (d - a)) by
          rwa [sub_sub_sub_cancel_right, add_sub_cancel_left])
      have hu : u.1 = f := rfl
      have hv : v.1 = f := rfl
      have huv : (Site.shiftWeight a).map u = v :=
        Subtype.ext (((Site.shiftWeight_map_val a u).trans hu).trans hv.symm)
      have h₁ : shiftTot a M U (act ((X.twist a).obj M) U f (totOf ((X.twist a).obj M) U d x)) =
          totOf M U (d + i - a) (M.obj.map ((Site.shiftWeight a).map u) x) :=
        (congrArg (shiftTot a M U) (act_totOf rfl hf x)).trans
          (shiftTot_totOf a M U (d + i) _)
      have h₂ : act M U f (totOf M U (d - a) x) = totOf M U (d + i - a) (M.obj.map v x) :=
        act_totOf (show d - a + i = d + i - a by ring) hf x
      rw [huv] at h₁
      exact h₁.trans (h₂.symm.trans (congrArg (act M U f) (shiftTot_totOf a M U d x).symm))

/-- The sum of the weights does not see a twist for restriction. -/
theorem shiftTot_totRes (a : ℤ) (M : X.Modules) {U V : P} (h : U ≤ V)
    (t : Tot ((X.twist a).obj M) U) :
    shiftTot a M V (totRes ((X.twist a).obj M) h t) = totRes M h (shiftTot a M U t) := by
  induction t using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | of d x =>
    have huv : (Site.shiftWeight a).map (homComponent (X := X) h d d 1) =
        homComponent h (d - a) (d - a) 1 :=
      Subtype.ext (((Site.shiftWeight_map_val a (homComponent (X := X) h d d 1)).trans
        (homComponent_coe h (by rw [sub_self]; exact one_mem_piece V))).trans
          (homComponent_coe h (by rw [sub_self]; exact one_mem_piece V)).symm)
    have h₀ : totRes ((X.twist a).obj M) h (totOf ((X.twist a).obj M) U d x) =
        totOf ((X.twist a).obj M) V d
          (((X.twist a).obj M).obj.map (homComponent h d d 1) x) :=
      DirectSum.toModule_lof _ _ _
    have h₁ : shiftTot a M V (totRes ((X.twist a).obj M) h (totOf ((X.twist a).obj M) U d x)) =
        totOf M V (d - a) (M.obj.map ((Site.shiftWeight a).map (homComponent h d d 1)) x) :=
      (congrArg (shiftTot a M V) h₀).trans (shiftTot_totOf a M V d _)
    have h₂ : totRes M h (totOf M U (d - a) x) =
        totOf M V (d - a) (M.obj.map (homComponent h (d - a) (d - a) 1) x) :=
      DirectSum.toModule_lof _ _ _
    rw [huv] at h₁
    exact h₁.trans (h₂.symm.trans (congrArg (totRes M h) (shiftTot_totOf a M U d x).symm))

theorem shiftTot_totMapLin (a : ℤ) {M M' : X.Modules} (φ : M ⟶ M') (U : P)
    (t : Tot ((X.twist a).obj M) U) :
    shiftTot a M' U (totMapLin U ((X.twist a).map φ) t) =
      totMapLin U φ (shiftTot a M U t) := by
  induction t using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | of d x =>
    exact ((congrArg (shiftTot a M' U) (totMapLin_totOf ((X.twist a).map φ) d x)).trans
      (shiftTot_totOf a M' U d _)).trans
        ((totMapLin_totOf φ (d - a) x).symm.trans
          (congrArg (totMapLin U φ) (shiftTot_totOf a M U d x).symm))

namespace External

variable {a b c : ℤ} (h : a + b = c) (M : X.Modules) (N : Y.Modules)

variable (a b) in
/-- The tensors of sections of twisted modules, as tensors of sections. -/
def shiftPair (U : P × Q) :
    PairTot ((X.twist a).obj M) ((Y.twist b).obj N) U ≃ₗ[ℂ] PairTot M N U :=
  TensorProduct.congr (LinearEquiv.ofBijective _ (bijective_shiftTot a M U.1))
    (LinearEquiv.ofBijective _ (bijective_shiftTot b N U.2))

theorem shiftPair_tmul (U : P × Q) (s : Tot ((X.twist a).obj M) U.1)
    (t : Tot ((Y.twist b).obj N) U.2) :
    shiftPair a b M N U (s ⊗ₜ t) = shiftTot a M U.1 s ⊗ₜ shiftTot b N U.2 t :=
  TensorProduct.congr_tmul _ _ _ _

theorem shiftPair_totOf (U : P × Q) (i j : ℤ) (x : M.obj.obj (⟨U.1, i - a⟩ : X.Site))
    (y : N.obj.obj (⟨U.2, j - b⟩ : Y.Site)) :
    shiftPair a b M N U
        (totOf ((X.twist a).obj M) U.1 i x ⊗ₜ totOf ((Y.twist b).obj N) U.2 j y) =
      totOf M U.1 (i - a) x ⊗ₜ totOf N U.2 (j - b) y :=
  (shiftPair_tmul M N U _ _).trans
    (congrArg₂ (· ⊗ₜ[ℂ] ·) (shiftTot_totOf a M U.1 i x) (shiftTot_totOf b N U.2 j y))

include h in
theorem shiftPair_weightProj (U : P × Q) (k : ℤ)
    (z : PairTot ((X.twist a).obj M) ((Y.twist b).obj N) U) :
    shiftPair a b M N U (weightProj _ _ U k z) =
      weightProj M N U (k - c) (shiftPair a b M N U z) := by
  induction z using pairTot_induction with
  | hadd z z' hz hz' => simp only [map_add, hz, hz']
  | htmul i j x y =>
    have h₁ := congrArg (shiftPair a b M N U)
      (weightProj_totOf ((X.twist a).obj M) ((Y.twist b).obj N) U k i j x y)
    have h₂ := congrArg (weightProj M N U (k - c))
      (shiftPair_totOf (a := a) (b := b) M N U i j x y)
    have h₃ := weightProj_totOf M N U (k - c) (i - a) (j - b) x y
    refine h₁.trans (Eq.trans ?_ (h₂.trans h₃).symm)
    by_cases hij : i + j = k
    · rw [if_pos hij, if_pos (show i - a + (j - b) = k - c by omega)]
      exact shiftPair_totOf M N U i j x y
    · rw [if_neg hij, if_neg (show ¬i - a + (j - b) = k - c by omega)]
      exact map_zero (shiftPair a b M N U)

include h in
theorem shiftPair_mem (A : (X.prod Y).Site)
    {z : PairTot ((X.twist a).obj M) ((Y.twist b).obj N) A.pos}
    (hz : z ∈ weightPart _ _ A) :
    shiftPair a b M N A.pos z ∈ weightPart M N ⟨A.pos, A.wt - c⟩ := by
  rw [← weightProj_eq_self _ _ hz, shiftPair_weightProj h]
  exact weightProj_mem M N ⟨A.pos, A.wt - c⟩ _

include h in
theorem exists_shiftPair_eq (A : (X.prod Y).Site) {w : PairTot M N A.pos}
    (hw : w ∈ weightPart M N ⟨A.pos, A.wt - c⟩) :
    ∃ z ∈ weightPart ((X.twist a).obj M) ((Y.twist b).obj N) A,
      shiftPair a b M N A.pos z = w := by
  refine ⟨_, weightProj_mem _ _ A ((shiftPair a b M N A.pos).symm w), ?_⟩
  rw [shiftPair_weightProj h, LinearEquiv.apply_symm_apply]
  exact weightProj_eq_self M N (A := ⟨A.pos, A.wt - c⟩) hw

theorem shiftPair_pairAct (U : P × Q) (s : X.ring U.1 ⊗[ℂ] Y.ring U.2)
    (z : PairTot ((X.twist a).obj M) ((Y.twist b).obj N) U) :
    shiftPair a b M N U (pairAct _ _ U s z) = pairAct M N U s (shiftPair a b M N U z) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul f g =>
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul x y =>
      rw [pairAct_tmul, pairAct_tmul, TensorProduct.map_tmul, shiftPair_tmul, shiftPair_tmul,
        TensorProduct.map_tmul, shiftTot_act, shiftTot_act]

theorem shiftPair_pairRes {U V : P × Q} (hUV : U ≤ V)
    (z : PairTot ((X.twist a).obj M) ((Y.twist b).obj N) U) :
    shiftPair a b M N V (pairRes _ _ hUV z) = pairRes M N hUV (shiftPair a b M N U z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    rw [pairRes_tmul, shiftPair_tmul, shiftPair_tmul, pairRes_tmul, shiftTot_totRes,
      shiftTot_totRes]

theorem shiftPair_pairMap {A B : (X.prod Y).Site} (f : A ⟶ B)
    (z : PairTot ((X.twist a).obj M) ((Y.twist b).obj N) A.pos) :
    shiftPair a b M N B.pos (pairMap _ _ f z) =
      pairMap M N ((Site.shiftWeight c).map f) (shiftPair a b M N A.pos z) := by
  by_cases hAB : A.pos ≤ B.pos
  · refine (congrArg (shiftPair a b M N B.pos) (pairMap_of_le _ _ f hAB z)).trans ?_
    refine (shiftPair_pairAct (a := a) (b := b) M N B.pos f.1 _).trans ?_
    refine ((congrArg (pairAct M N B.pos f.1)
      (shiftPair_pairRes (a := a) (b := b) M N hAB z))).trans ?_
    exact ((pairMap_of_le M N ((Site.shiftWeight c).map f) hAB
      (shiftPair a b M N A.pos z)).trans
        (congrArg (fun s => pairAct M N B.pos s
          (pairRes M N hAB (shiftPair a b M N A.pos z))) (Site.shiftWeight_map_val c f))).symm
  · rw [pairMap, dif_neg hAB, LinearMap.zero_apply, map_zero]
    have h0 : pairMap M N ((Site.shiftWeight c).map f) = 0 := dif_neg hAB
    exact (LinearMap.congr_fun h0 (shiftPair a b M N A.pos z)).symm

/-- The comparison on the weight parts. -/
def shiftWeightPart (A : (X.prod Y).Site) :
    weightPart ((X.twist a).obj M) ((Y.twist b).obj N) A →ₗ[ℂ]
      weightPart M N ((Site.shiftWeight c).obj A) :=
  LinearMap.codRestrict (weightPart M N ((Site.shiftWeight c).obj A))
    ((shiftPair a b M N A.pos).toLinearMap ∘ₗ Submodule.subtype _)
    fun z => shiftPair_mem h M N A z.2

theorem coe_shiftWeightPart (A : (X.prod Y).Site)
    (z : weightPart ((X.twist a).obj M) ((Y.twist b).obj N) A) :
    ((shiftWeightPart h M N A z).1 : PairTot M N A.pos) = shiftPair a b M N A.pos z.1 :=
  LinearMap.codRestrict_apply _ _ _

theorem bijective_shiftWeightPart (A : (X.prod Y).Site) :
    Function.Bijective (shiftWeightPart h M N A) := by
  refine ⟨fun z z' hz => Subtype.ext ((shiftPair a b M N A.pos).injective ?_), fun w => ?_⟩
  · exact ((coe_shiftWeightPart h M N A z).symm.trans (congrArg Subtype.val hz)).trans
      (coe_shiftWeightPart h M N A z')
  · obtain ⟨z, hz, hzw⟩ := exists_shiftPair_eq h M N A w.2
    exact ⟨⟨z, hz⟩, Subtype.ext ((coe_shiftWeightPart h M N A ⟨z, hz⟩).trans hzw)⟩

/-- **The external product of twisted modules is the twisted external product.** -/
def twistObjIso :
    obj ((X.twist a).obj M) ((Y.twist b).obj N) ≅ ((X.prod Y).twist c).obj (obj M N) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun A => (LinearEquiv.ofBijective _ (bijective_shiftWeightPart h M N A)).toModuleIso)
    fun {A B} f => ModuleCat.hom_ext <| LinearMap.ext
      fun (z : weightPart ((X.twist a).obj M) ((Y.twist b).obj N) A) => Subtype.ext
        ((coe_shiftWeightPart h M N B
            ⟨pairMap _ _ f z.1, pairMap_mem _ _ f z.2⟩).trans
          ((shiftPair_pairMap M N f z.1).trans
            (congrArg (pairMap M N ((Site.shiftWeight c).map f))
              (coe_shiftWeightPart h M N A z).symm))))

variable {M N}

theorem shiftPair_pairTotMap {M' : X.Modules} {N' : Y.Modules} (φ : M ⟶ M') (ψ : N ⟶ N')
    (U : P × Q) (z : PairTot ((X.twist a).obj M) ((Y.twist b).obj N) U) :
    shiftPair a b M' N' U (pairTotMap ((X.twist a).map φ) ((Y.twist b).map ψ) U z) =
      pairTotMap φ ψ U (shiftPair a b M N U z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    rw [pairTotMap, TensorProduct.map_tmul, shiftPair_tmul, shiftPair_tmul, pairTotMap,
      TensorProduct.map_tmul, shiftTot_totMapLin, shiftTot_totMapLin]

theorem twistObjIso_naturality {M' : X.Modules} {N' : Y.Modules} (φ : M ⟶ M') (ψ : N ⟶ N') :
    map ((X.twist a).map φ) ((Y.twist b).map ψ) ≫ (twistObjIso h M' N').hom =
      (twistObjIso h M N).hom ≫ ((X.prod Y).twist c).map (map φ ψ) :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A => ModuleCat.hom_ext <| LinearMap.ext
    fun (z : weightPart ((X.twist a).obj M) ((Y.twist b).obj N) A) => Subtype.ext
      ((coe_shiftWeightPart h M' N' A
          ⟨pairTotMap ((X.twist a).map φ) ((Y.twist b).map ψ) A.pos z.1,
            pairTotMap_mem _ _ A z.2⟩).trans
        ((shiftPair_pairTotMap φ ψ A.pos z.1).trans
          (congrArg (pairTotMap φ ψ A.pos) (coe_shiftWeightPart h M N A z).symm)))

end External

open External

variable (X Y) in
/-- **External products of twisted modules**, naturally in both variables. -/
def externalProductTwistIso {a b c : ℤ} (h : a + b = c) :
    X.twist a ⋙ externalProduct X Y ⋙ (Functor.whiskeringLeft _ _ _).obj (Y.twist b) ≅
      externalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj ((X.prod Y).twist c) :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents (fun N => twistObjIso h M N) fun ψ => by
      show External.map (𝟙 ((X.twist a).obj M)) ((Y.twist b).map ψ) ≫ _ = _
      rw [← (X.twist a).map_id M]
      exact twistObjIso_naturality h (𝟙 M) ψ)
    fun {M M'} φ => NatTrans.ext <| funext fun N => by
      show External.map ((X.twist a).map φ) (𝟙 ((Y.twist b).obj N)) ≫ _ = _
      rw [← (Y.twist b).map_id N]
      exact twistObjIso_naturality h φ (𝟙 N)

/-- Twisting by zero is the identity, as functors. -/
def twistZeroFunctorIso : X.twist 0 ≅ 𝟭 X.Modules :=
  NatIso.ofComponents (fun M => twistZeroIso M) fun {_ _} g => by
    ext A y
    exact (ConcreteCategory.congr_hom
      (g.hom.naturality (Site.shiftWeightZeroIso.hom.app A)) y).symm

variable (X Y) in
/-- The external product commutes with twists of the first factor. -/
def twistExternalProductIso (m : ℤ) :
    X.twist m ⋙ externalProduct X Y ≅
      externalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj ((X.prod Y).twist m) :=
  (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft (externalProduct X Y)
      ((Functor.whiskeringLeft _ _ _).mapIso (twistZeroFunctorIso (X := Y)) ≪≫
        Functor.whiskeringLeftObjIdIso))).symm ≪≫
    externalProductTwistIso X Y (add_zero m)

variable (X Y) in
/-- The external product commutes with twists of the second factor. -/
def externalProductTwistRightIso (m : ℤ) :
    externalProduct X Y ⋙ (Functor.whiskeringLeft _ _ _).obj (Y.twist m) ≅
      externalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj ((X.prod Y).twist m) :=
  (Functor.isoWhiskerRight (twistZeroFunctorIso (X := X))
      (externalProduct X Y ⋙ (Functor.whiskeringLeft _ _ _).obj (Y.twist m))).symm ≪≫
    externalProductTwistIso X Y (zero_add m)

end AlgebraicGeometry.GradedRingDiagram

end
