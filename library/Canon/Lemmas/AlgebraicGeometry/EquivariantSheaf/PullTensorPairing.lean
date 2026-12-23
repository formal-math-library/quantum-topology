/-
The pullback tensored with a module as a tensor product along the diagonal.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackTot
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SectionPairing

/-!
# The pullback tensored with a module as a tensor product along the diagonal

A function times a pulled back section paired with a section of `P` is their tensor, and this
pairing makes the pullback of a module, externally multiplied with `P` and restricted to the
diagonal, the pullback tensored with `P`, naturally.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Map.pullSectionPairing`
* `AlgebraicGeometry.GradedRingDiagram.Map.diagonalPullTensorIso`
-/

open CategoryTheory CategoryTheory.Linear TensorProduct LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open CategoryTheory.Linear.RightModule

/-- A natural family of isomorphisms out of the values of a functor of two variables at a fixed
second argument. -/
def flipCompNatIso {C A₁ A₂ A B : Type*} [Category C] [Category A₁] [Category A₂] [Category A]
    [Category B] (F : C ⥤ A₁) (E : A₁ ⥤ A₂ ⥤ A) (N : A₂) (T : A ⥤ B) (G : C ⥤ B)
    (e : ∀ c, T.obj ((E.obj (F.obj c)).obj N) ⟶ G.obj c) (he : ∀ c, IsIso (e c))
    (h : ∀ {c c' : C} (f : c ⟶ c'), T.map ((E.map (F.map f)).app N) ≫ e c' = e c ≫ G.map f) :
    F ⋙ E.flip.obj N ⋙ T ≅ G :=
  NatIso.ofComponents (fun c => @asIso _ _ _ _ (e c) (he c)) fun f => h f

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'}

namespace SectionPairing

/-- A natural family of pairings that are tensor products on every open gives a natural tensor
product along the diagonal. -/
def descTensorNatIso {C : Type*} [Category C] (F G : C ⥤ Z.Modules) (N : Z.Modules)
    (β : ∀ c, SectionPairing (F.obj c) N (G.obj c))
    (hbij : ∀ c U, Function.Bijective (TensorProduct.lift ((β c).bilin U)))
    (h : ∀ {c c' : C} (f : c ⟶ c') U x y,
      (β c').bilin U (totMap U (F.map f) x) y = totMap U (G.map f) ((β c).bilin U x y)) :
    F ⋙ (externalProduct Z Z).flip.obj N ⋙ tensorWith (Map.diagonal Z).bimodule ≅ G :=
  flipCompNatIso F (externalProduct Z Z) N (tensorWith (Map.diagonal Z).bimodule) G
    (fun c => (β c).toPairing.descTensor) (fun c => (β c).isIso_descTensor (hbij c))
    fun {c c'} f => (β c).map₂_comp_descTensor (β c') (φ := F.map f) (ψ := 𝟙 N) (G.map f)
      (fun U x y => (congrArg ((β c').bilin U _)
        (LinearMap.congr_fun (External.totMapLin_id N U) y)).trans (h f U x y)) rfl

end SectionPairing

namespace Map

variable (φ : Map Z X) (P : Z.Modules) (M : X.Modules)

/-- The tensor of sections commutes with restriction. -/
theorem pairTot_totRes {U U' : P'} (h : U ≤ U') (z : Tot M (φ.base U)) (w : Tot P U) :
    totRes ((φ.pullTensor P).obj M) h (φ.pairTot P U M z w) =
      φ.pairTot P U' M (totRes M (φ.base_monotone h) z) (totRes P h w) := by
  induction z using DirectSum.induction_on with
  | zero =>
    exact ((congrArg (totRes _ h) (LinearMap.congr_fun (map_zero (φ.pairTot P U M)) w)).trans
      (map_zero _)).trans (LinearMap.congr_fun ((congrArg (φ.pairTot P U' M) (map_zero _)).trans
        (map_zero _)) _).symm
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | of e x =>
    induction w using DirectSum.induction_on with
    | zero =>
      exact ((congrArg (totRes _ h) (map_zero _)).trans (map_zero _)).trans
        ((congrArg (φ.pairTot P U' M _) (map_zero _)).trans (map_zero _)).symm
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | of j p =>
      show totRes _ h (φ.pairTot P U M (totOf M _ e x) (totOf P U j p)) =
        φ.pairTot P U' M (totRes M _ (totOf M _ e x)) (totRes P h (totOf P U j p))
      rw [φ.pairTot_totOf, BarOpen.totRes_totOf, BarOpen.totRes_totOf, BarOpen.totRes_totOf,
        φ.pairTot_totOf]
      refine congrArg (totOf _ U' (e + j)) ?_
      refine (obj_map_tensorMk (φ.tensorBimodule P) M _ _ x _).trans ?_
      let t : (⟨φ.base U, e⟩ : X.Site) ⟶ ⟨φ.base U', e⟩ :=
        homComponent (φ.base_monotone h) e e 1
      refine Eq.trans (congrArg (fun q => tensorMk (φ.tensorBimodule P) M _ _ (x ⊗ₜ[ℂ] q))
        (Subtype.ext ?_)) (tensorMk_balanced (φ.tensorBimodule P) M t ⟨U', e + j⟩ x _)
      refine DirectSum.of_injective (β := fun d : ℤ => P.obj.obj (⟨U', d⟩ : Z.Site)) (e + j - e) ?_
      let p' : P.obj.obj (⟨U', j⟩ : Z.Site) := P.obj.map (homComponent h j j 1) p
      show totOf P U' (e + j - e) (P.obj.map
          ((Site.shiftWeight e).map (homComponent (X := Z) h (e + j) (e + j) 1))
          (φ.castSection P U e j p).1) =
        totOf P U' (e + j - e)
          (P.obj.map (φ.pullArrow t ⟨U', e + j⟩) (φ.castSection P U' e j p').1)
      have h₁ := φ.totOf_castSection P U e j p
      have h₂ := φ.totOf_castSection P U' e j p'
      have hone : (1 : Z.ring U') ∈ Z.piece U' (e + j - (e + j)) := by
        rw [sub_self]; exact one_mem_piece U'
      refine (smul_totRes_totOf h ((Site.shiftWeight e).map
        (homComponent (X := Z) h (e + j) (e + j) 1)) _).symm.trans ?_
      refine Eq.trans ?_ (smul_totRes_totOf (le_refl U') (φ.pullArrow t ⟨U', e + j⟩) _)
      rw [totRes_self, Site.shiftWeight_map_val, homComponent_coe h hone, one_smul,
        pullArrow_coe]
      show totRes P h (totOf P U (e + j - e) (φ.castSection P U e j p).1) =
        φ.pullFun t U' • totOf P U' (e + j - e) (φ.castSection P U' e j p').1
      rw [h₁, h₂, φ.pullFun_of_le t le_rfl, X.res_self, homComponent_coe (φ.base_monotone h)
        (by rw [sub_self]; exact one_mem_piece _), map_one, one_smul]
      exact BarOpen.totRes_totOf P h j p

variable (U : P')

open scoped Classical in
/-- A function times a pulled back section, paired with sections of `P`. -/
def pullPairValue (i : ℤ) (A : X.Site) : M.obj.obj A →ₗ[ℂ] φ.homTo A (⟨U, i⟩ : Z.Site) →ₗ[ℂ]
    Tot P U →ₗ[ℂ] Tot ((φ.pullTensor P).obj M) U :=
  if h : A.pos ≤ φ.base U then
    LinearMap.mk₂ ℂ (fun x y => y.1 • φ.pairTot P U M (totRes M h (totOf M A.pos A.wt x)))
      (fun x x' y => by rw [map_add, map_add, map_add, smul_add])
      (fun c x y => by
        rw [map_smul, ← algebraMap_smul (X.ring A.pos) c (totOf M A.pos A.wt x), map_smulₛₗ]
        rw [show (X.res h).toRingHom (algebraMap ℂ _ c) = algebraMap ℂ _ c from
          (X.res h).commutes c, algebraMap_smul, map_smul, smul_comm])
      (fun x y y' => add_smul y.1 y'.1 _)
      fun c x y => smul_assoc c y.1 _
  else 0

theorem pullPairValue_of_le {i : ℤ} {A : X.Site} (h : A.pos ≤ φ.base U) (x : M.obj.obj A)
    (y : φ.homTo A (⟨U, i⟩ : Z.Site)) (w : Tot P U) :
    φ.pullPairValue P M U i A x y w =
      y.1 • φ.pairTot P U M (totRes M h (totOf M A.pos A.wt x)) w := by
  rw [pullPairValue, dif_pos h]
  rfl

theorem pullPairValue_balanced (i : ℤ) {A' A : X.Site} (f : A' ⟶ A) (x : M.obj.obj A')
    (y : φ.homTo A (⟨U, i⟩ : Z.Site)) :
    φ.pullPairValue P M U i A (M.obj.map f x) y =
      φ.pullPairValue P M U i A' x ((φ.bimodule.map f.op).hom.app ⟨U, i⟩ y) := by
  by_cases hA : A.pos ≤ φ.base U
  swap
  · obtain rfl : y = 0 := Subtype.ext (y.2.2 hA)
    exact (map_zero _).trans ((congrArg (φ.pullPairValue P M U i A' x) (map_zero _)).trans
      (map_zero _)).symm
  refine LinearMap.ext fun w => ?_
  rw [φ.pullPairValue_of_le P M U hA]
  by_cases h1 : A'.pos ≤ A.pos
  · refine Eq.trans ?_ (φ.pullPairValue_of_le P M U (h1.trans hA) x _ w).symm
    have hx : totRes M hA (totOf M A.pos A.wt (M.obj.map f x)) =
        X.res hA f.1 • totRes M (h1.trans hA) (totOf M A'.pos A'.wt x) := by
      rw [← smul_totRes_totOf h1 f x, map_smulₛₗ, totRes_trans]
      rfl
    show y.1 • _ = (φ.pullFun f U * y.1) • _
    rw [hx, φ.pairTot_smul_left, φ.pairTot_smul_right, smul_smul, φ.pullFun_of_le f hA, mul_comm]
  · obtain rfl : f = 0 := Subtype.ext (f.2.2 h1)
    rw [Functor.map_zero]
    show y.1 • φ.pairTot P U M (totRes M hA (totOf M A.pos A.wt 0)) w =
      φ.pullPairValue P M U i A' x ((φ.bimodule.map (0 : A' ⟶ A).op).hom.app ⟨U, i⟩ y) w
    have h0 : ((φ.bimodule.map (0 : A' ⟶ A).op).hom.app ⟨U, i⟩ y :
        φ.homTo A' (⟨U, i⟩ : Z.Site)) = 0 := Subtype.ext <| by
      show φ.pullFun (0 : A' ⟶ A) U * y.1 = 0
      rw [φ.pullFun_of_le _ hA]
      exact (congrArg (· * y.1) ((congrArg _ (map_zero _)).trans (map_zero _))).trans (zero_mul _)
    exact ((congrArg (y.1 • ·) (LinearMap.congr_fun ((congrArg (φ.pairTot P U M)
      ((congrArg (totRes M hA) (map_zero _)).trans (map_zero _))).trans (map_zero _)) w)).trans
        (smul_zero _)).trans
      (LinearMap.congr_fun ((congrArg (φ.pullPairValue P M U i A' x) h0).trans (map_zero _)) w).symm

open scoped Classical in
/-- Sections of the pullback paired with those of `P`. -/
def pullPairLin : Tot (pullModule φ M) U →ₗ[ℂ] Tot P U →ₗ[ℂ]
    Tot ((φ.pullTensor P).obj M) U :=
  DirectSum.toModule ℂ ℤ _ fun i => descValue φ.bimodule (φ.pullPairValue P M U i)
    fun f x y => φ.pullPairValue_balanced P M U i f x y

theorem pullPairLin_tensorMk (i : ℤ) (A : X.Site) (x : M.obj.obj A)
    (y : φ.homTo A (⟨U, i⟩ : Z.Site)) :
    φ.pullPairLin P M U (totOf (pullModule φ M) U i (tensorMk φ.bimodule M A ⟨U, i⟩ (x ⊗ₜ y))) =
      φ.pullPairValue P M U i A x y := by
  classical
  exact (DirectSum.toModule_lof ℂ (M := fun i : ℤ => (pullModule φ M).obj.obj (⟨U, i⟩ : Z.Site))
    (φ := fun i => descValue φ.bimodule (φ.pullPairValue P M U i)
      fun f x y => φ.pullPairValue_balanced P M U i f x y) i _).trans
    (descValue_tensorMk φ.bimodule (φ.pullPairValue P M U i)
      (fun f x y => φ.pullPairValue_balanced P M U i f x y) A x y)

/-- The sums of weights of a pullback are spanned by functions times pulled back sections. -/
theorem pull_induction {motive : Tot (pullModule φ M) U → Prop} (zero : motive 0)
    (add : ∀ z z', motive z → motive z' → motive (z + z'))
    (smul : ∀ (r : Z.ring U) z, motive (r • pullTot φ M U z))
    (z : Tot (pullModule φ M) U) : motive z := by
  induction z using DirectSum.induction_on with
  | zero => exact zero
  | add z z' hz hz' => exact add z z' hz hz'
  | of i t =>
    induction t using tensorValue_induction with
    | zero => exact (map_zero (totOf (pullModule φ M) U i)).symm ▸ zero
    | add t t' ht ht' =>
      exact (map_add (totOf (pullModule φ M) U i) t t').symm ▸ add _ _ ht ht'
    | tmul A x y =>
      change φ.homTo A (⟨U, i⟩ : Z.Site) at y
      by_cases hA : A.pos ≤ φ.base U
      · exact smul_pullTot_totRes φ M hA y x ▸ smul y.1 _
      · obtain rfl : y = 0 := Subtype.ext (y.2.2 hA)
        show motive (totOf (pullModule φ M) U i (tensorMk φ.bimodule M A ⟨U, i⟩
          (x ⊗ₜ (0 : φ.homTo A (⟨U, i⟩ : Z.Site)))))
        exact ((congrArg (fun v => totOf (pullModule φ M) U i (tensorMk φ.bimodule M A ⟨U, i⟩ v))
          (TensorProduct.tmul_zero _ x)).trans ((congrArg _ (map_zero _)).trans
            (map_zero _))).symm ▸ zero

theorem pullPairLin_smul_pullTot (r : Z.ring U) (z : Tot M (φ.base U)) (w : Tot P U) :
    φ.pullPairLin P M U (r • pullTot φ M U z) w = r • φ.pairTot P U M z w := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, smul_add, LinearMap.add_apply, hz, hz']
  | of e x =>
    induction r using piece_induction with
    | hadd a b ha hb => simp only [add_smul, map_add, LinearMap.add_apply, ha, hb]
    | hpiece k a ha =>
      let y : φ.homTo (⟨φ.base U, e⟩ : X.Site) (⟨U, e + k⟩ : Z.Site) :=
        ⟨a, by rw [add_sub_cancel_left]; exact ha, fun hn => absurd le_rfl hn⟩
      have key := smul_pullTot_totRes φ M (A := (⟨φ.base U, e⟩ : X.Site)) le_rfl y x
      rw [totRes_self] at key
      show φ.pullPairLin P M U (a • pullTot φ M U (totOf M _ e x)) w =
        a • φ.pairTot P U M (totOf M _ e x) w
      rw [key, φ.pullPairLin_tensorMk, φ.pullPairValue_of_le P M U le_rfl, totRes_self]

theorem pullPairLin_smul_left (s : Z.ring U) (z : Tot (pullModule φ M) U) (w : Tot P U) :
    φ.pullPairLin P M U (s • z) w = s • φ.pullPairLin P M U z w := by
  induction z using φ.pull_induction M U with
  | zero => simp
  | add z z' hz hz' => simp only [smul_add, map_add, LinearMap.add_apply, hz, hz']
  | smul r z => rw [smul_smul, pullPairLin_smul_pullTot, pullPairLin_smul_pullTot, smul_smul]

theorem pullPairLin_smul_right (s : Z.ring U) (z : Tot (pullModule φ M) U) (w : Tot P U) :
    φ.pullPairLin P M U z (s • w) = s • φ.pullPairLin P M U z w := by
  induction z using φ.pull_induction M U with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, smul_add, hz, hz']
  | smul r z =>
    rw [pullPairLin_smul_pullTot, pullPairLin_smul_pullTot, pairTot_smul_right, smul_comm]

theorem exists_pairTot_eq (e j : ℤ) (x : M.obj.obj (⟨φ.base U, e⟩ : X.Site))
    (p : P.obj.obj (⟨U, j⟩ : Z.Site)) :
    ∃ c, φ.pairTot P U M (totOf M (φ.base U) e x) (totOf P U j p) =
      totOf ((φ.pullTensor P).obj M) U (e + j) c :=
  ⟨_, φ.pairTot_totOf P U M e j x p⟩

theorem exists_pullPairLin_eq (i j : ℤ) (z : (pullModule φ M).obj.obj (⟨U, i⟩ : Z.Site))
    (p : P.obj.obj (⟨U, j⟩ : Z.Site)) :
    ∃ c, φ.pullPairLin P M U (totOf (pullModule φ M) U i z) (totOf P U j p) =
      totOf ((φ.pullTensor P).obj M) U (i + j) c := by
  induction z using tensorValue_induction with
  | zero => exact ⟨0, by simp⟩
  | add z z' hz hz' =>
    obtain ⟨c, hc⟩ := hz
    obtain ⟨c', hc'⟩ := hz'
    exact ⟨c + c', by rw [map_add, map_add, LinearMap.add_apply, hc, hc', map_add]⟩
  | tmul A x y =>
    change φ.homTo A (⟨U, i⟩ : Z.Site) at y
    by_cases hA : A.pos ≤ φ.base U
    · obtain ⟨c, hc⟩ := φ.exists_pairTot_eq P M U A.wt j
        (M.obj.map (homComponent hA A.wt A.wt 1) x) p
      have key : φ.pullPairLin P M U (totOf (pullModule φ M) U i
          (tensorMk φ.bimodule M A ⟨U, i⟩ (x ⊗ₜ y))) (totOf P U j p) =
          y.1 • totOf ((φ.pullTensor P).obj M) U (A.wt + j) c := by
        rw [φ.pullPairLin_tensorMk, φ.pullPairValue_of_le P M U hA,
          BarOpen.totRes_totOf M hA A.wt x, hc]
      exact ⟨_, key.trans (smul_totOf (i := i - A.wt) (e := i + j) (by ring) y.2.1 c)⟩
    · obtain rfl : y = 0 := Subtype.ext (y.2.2 hA)
      exact ⟨0, by
        rw [φ.pullPairLin_tensorMk, map_zero, LinearMap.zero_apply, map_zero]⟩

/-- **Sections of the pullback paired with those of `P`.** -/
def pullSectionPairing : SectionPairing (pullModule φ M) P ((φ.pullTensor P).obj M) where
  bilin U := LinearMap.mk₂ (Z.ring U) (fun z w => φ.pullPairLin P M U z w)
    (fun z z' w => LinearMap.congr_fun (map_add (φ.pullPairLin P M U) z z') w)
    (fun s z w => φ.pullPairLin_smul_left P M U s z w)
    (fun z w w' => map_add (φ.pullPairLin P M U z) w w')
    fun s z w => φ.pullPairLin_smul_right P M U s z w
  res {U V} h z w := by
    show totRes _ h (φ.pullPairLin P M U z w) =
      φ.pullPairLin P M V (totRes _ h z) (totRes P h w)
    induction z using φ.pull_induction M U with
    | zero =>
      exact ((congrArg (totRes _ h) (LinearMap.congr_fun (map_zero (φ.pullPairLin P M U)) w)).trans
        (map_zero _)).trans (LinearMap.congr_fun ((congrArg (φ.pullPairLin P M V)
          (map_zero _)).trans (map_zero _)) _).symm
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
    | smul r z =>
      rw [pullPairLin_smul_pullTot, map_smulₛₗ, map_smulₛₗ, ← pullTot_totRes, pairTot_totRes,
        pullPairLin_smul_pullTot]
  weight U i j z p := φ.exists_pullPairLin_eq P M U i j z p

/-- On every open it is the tensor product. -/
theorem bijective_lift_pullSectionPairing :
    Function.Bijective (TensorProduct.lift ((φ.pullSectionPairing P M).bilin U)) := by
  let g : Tot M (φ.base U) ⊗[X.ring (φ.base U)] φ.openFactor P U →+
      Tot (pullModule φ M) U ⊗[Z.ring U] Tot P U :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk'
        (fun z => AddMonoidHom.mk'
          (fun w => pullTot φ M U z ⊗ₜ[Z.ring U] (φ.factorOf P U).symm w)
          fun w w' => by rw [map_add, TensorProduct.tmul_add])
        fun z z' => AddMonoidHom.ext fun w =>
          (congrArg (· ⊗ₜ[Z.ring U] _) (map_add _ z z')).trans (TensorProduct.add_tmul _ _ _))
      fun r z w => by
        show pullTot φ M U (r • z) ⊗ₜ[Z.ring U] (φ.factorOf P U).symm w =
          pullTot φ M U z ⊗ₜ[Z.ring U] (φ.app U r • (φ.factorOf P U).symm w)
        rw [pullTot_smul, TensorProduct.smul_tmul]
  let L := TensorProduct.lift ((φ.pullSectionPairing P M).bilin U)
  have hg : ∀ t, L (g t) = φ.tensorToPull P U M t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul z w =>
      obtain ⟨w, rfl⟩ := (φ.factorOf P U).surjective w
      show φ.pullPairLin P M U (pullTot φ M U z) w = φ.pairTot P U M z w
      rw [← one_smul (Z.ring U) (pullTot φ M U z), pullPairLin_smul_pullTot, one_smul]
  have hsurj : Function.Surjective g := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero g⟩
    | add t t' ht ht' =>
      obtain ⟨s, rfl⟩ := ht
      obtain ⟨s', rfl⟩ := ht'
      exact ⟨s + s', map_add g s s'⟩
    | tmul z w =>
      induction z using φ.pull_induction M U with
      | zero => exact ⟨0, by rw [map_zero, TensorProduct.zero_tmul]⟩
      | add z z' hz hz' =>
        obtain ⟨s, hs⟩ := hz
        obtain ⟨s', hs'⟩ := hz'
        exact ⟨s + s', by rw [map_add, hs, hs', TensorProduct.add_tmul]⟩
      | smul r z => exact ⟨z ⊗ₜ φ.factorOf P U (r • w), (TensorProduct.smul_tmul r _ w).symm⟩
  have hb : Function.Bijective (φ.tensorToPull P U M) :=
    (φ.pullTensorTotEquiv P U M).bijective
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    exact congrArg g (hb.1 ((hg a).symm.trans (hab.trans (hg b))))
  · obtain ⟨t, rfl⟩ := hb.2 y
    exact ⟨g t, hg t⟩

/-- The pairing is natural in the module. -/
theorem pullSectionPairing_naturality {M N : X.Modules} (χ : M ⟶ N)
    (z : Tot (pullModule φ M) U) (w : Tot P U) :
    φ.pullPairLin P N U (totMap U ((tensorWith φ.bimodule).map χ) z) w =
      totMap U ((φ.pullTensor P).map χ) (φ.pullPairLin P M U z w) := by
  induction z using φ.pull_induction M U with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | smul r z =>
    rw [map_smul, show totMap U ((tensorWith φ.bimodule).map χ) (pullTot φ M U z) =
      pullTot φ N U (totMap (φ.base U) χ z) from totMapLin_pullTot φ χ z,
      pullPairLin_smul_pullTot, pullPairLin_smul_pullTot, map_smul]
    refine congrArg (r • ·) ?_
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
    | of e x =>
      induction w using DirectSum.induction_on with
      | zero => simp
      | add w w' hw hw' => simp only [map_add, hw, hw']
      | of j p =>
        show φ.pairTot P U N (totMapLin _ χ (totOf M _ e x)) (totOf P U j p) =
          totMapLin U _ (φ.pairTot P U M (totOf M _ e x) (totOf P U j p))
        rw [totMapLin_totOf, pairTot_totOf, pairTot_totOf, totMapLin_totOf]
        exact congrArg (totOf _ U (e + j)) (tensorMk_map (φ.tensorBimodule P) χ _ _ x _).symm

/-- **The pullback, externally multiplied with `P` and restricted to the diagonal, is the pullback
tensored with `P`.** -/
def diagonalPullTensorIso :
    tensorWith φ.bimodule ⋙ (externalProduct Z Z).flip.obj P ⋙
      tensorWith (Map.diagonal Z).bimodule ≅ φ.pullTensor P :=
  SectionPairing.descTensorNatIso (tensorWith φ.bimodule) (φ.pullTensor P) P
    (fun M => φ.pullSectionPairing P M)
    (fun M U => φ.bijective_lift_pullSectionPairing P M U)
    fun χ U x y => φ.pullSectionPairing_naturality P U χ x y

end Map

end AlgebraicGeometry.GradedRingDiagram

end
