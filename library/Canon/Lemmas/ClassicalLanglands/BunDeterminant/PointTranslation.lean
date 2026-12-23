import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PerfectTwist
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointEval
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.PointResolution

/-!
# Translations of the trivial family over a point

For the curve `Spec k` the rational points `g` of `G` act on the trivial family over `Spec k` by
left translation. On a frame of the bundle of a representation `V` the translation has a matrix of
determinant `det (g | V)⁻¹`.

## Main statements

* `ClassicalLanglands.Bun.exists_matrix_translate`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace WithConv ClassicalLanglands.CurveBridge
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {g g' : X ⟶ Y} {M : Y.Modules} {N : X.Modules}

/-- A global section of a direct image, as a global section of the module. -/
def topOfPushforward (g : X ⟶ Y) (N : X.Modules) (s : Γ((pushforward g).obj N, ⊤)) : Γ(N, ⊤) :=
  s

/-- The adjoint of a map into a direct image, on pulled back global sections. -/
theorem app_top_eq_topOfPushforward (e : g = g') {φ : M ⟶ (pushforward g).obj N}
    {m : (pullback g').obj M ⟶ N} (hm : m = (pullbackCongr e).inv.app M ≫
      ((pullbackPushforwardAdjunction g).homEquiv _ _).symm φ) (s : Γ(M, ⊤))
    (x : Γ((pullback g').obj M, ⊤))
    (hx : ((pullbackCongr e).inv.app M).app ⊤ x = pullbackSec g M ⊤ s) :
    m.app ⊤ x = topOfPushforward g N (φ.app ⊤ s) := by
  have h {A B C : X.Modules} (a : A ⟶ B) (b : B ⟶ C) (x : Γ(A, ⊤)) :
      (a ≫ b).app ⊤ x = b.app ⊤ (a.app ⊤ x) := rfl
  rw [hm, h]
  exact (congrArg (((pullbackPushforwardAdjunction g).homEquiv _ _).symm φ |>.app ⊤) hx).trans
    (homEquiv_symm_pullbackSec g φ s)

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k]

variable (k) in
/-- The point, as a curve. -/
abbrev pointCurve : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable (k) in
/-- The point, as a test scheme. -/
abbrev pointBase : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k))

variable (k) in
/-- The point of the product of the two points. -/
def pointSection : pointBase k ⟶ pointCurve k ⊗ pointBase k :=
  lift (Over.homMk (pointBase k).hom (Category.comp_id _)) (𝟙 _)

theorem subsingleton_total (T : Over (Spec (CommRingCat.of k))) [Subsingleton T.left] :
    Subsingleton (DetCohomology.Total (pointCurve k).hom T) := by
  have : IsIso (pullback.snd (pointCurve k).hom T.hom) :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 (Spec (CommRingCat.of k))) T.hom))
  exact ⟨fun x y => (Scheme.Hom.homeomorph (pullback.snd (pointCurve k).hom T.hom)).injective
    (Subsingleton.elim (α := T.left) _ _)⟩

theorem eq_top_of_mem {Y : Scheme.{u}} [Subsingleton Y] {U : Y.Opens} {y : Y} (hy : y ∈ U) :
    U = ⊤ :=
  top_unique fun x _ => Subsingleton.elim y x ▸ hy

instance : Subsingleton (Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

instance : Subsingleton (pointBase k).left :=
  inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

variable (k H) in
/-- The trivial family over the point. -/
abbrev pointFamily :
    Bun (pointCurve k) ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  ⟨pointBase k, SchemeTorsor.trivial _ (pointCurve k ⊗ pointBase k)⟩

/-- A rational point as a constant map to the group. -/
def constantPoint (g : WithConv (H →ₐ[k] k)) :
    pointCurve k ⊗ pointBase k ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) :=
  snd _ _ ≫ Spec.mapMulEquiv g

/-- Left translation of the trivial family over the point by a rational point. -/
def translate (g : WithConv (H →ₐ[k] k)) : pointFamily k H ⟶ pointFamily k H where
  base := 𝟙 _
  map :=
    { hom := lift (fst (pointCurve k ⊗ pointBase k) _ ≫ (pointCurve k ◁ 𝟙 _))
        ((fst _ _ ≫ constantPoint g) * snd _ _)
      isPullback := by
        let Y := pointCurve k ⊗ pointBase k
        let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
        let φ : Y ⊗ G ⟶ Y ⊗ G := lift (fst Y G ≫ (pointCurve k ◁ 𝟙 (pointBase k)))
          ((fst Y G ≫ constantPoint g) * snd Y G)
        have : IsIso φ := by
          refine ⟨lift (fst Y G) ((fst Y G ≫ (constantPoint g)⁻¹) * snd Y G), ?_, ?_⟩ <;>
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [φ, Y, G, MonObj.comp_mul, GrpObj.comp_inv, ← _root_.mul_assoc]
        have : IsIso (pointCurve k ◁ 𝟙 (pointBase k)) := by
          rw [MonoidalCategory.whiskerLeft_id]; infer_instance
        exact IsPullback.of_horiz_isIso (fst := φ) ⟨lift_fst _ _⟩
      act_hom := by
        change lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
            lift (fst (pointCurve k ⊗ pointBase k) _ ≫ (pointCurve k ◁ 𝟙 _))
              ((fst _ _ ≫ constantPoint g) * snd _ _) =
          lift (fst _ _ ≫ lift (fst (pointCurve k ⊗ pointBase k) _ ≫ (pointCurve k ◁ 𝟙 _))
              ((fst _ _ ≫ constantPoint g) * snd _ _)) (snd _ _) ≫
            lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
        apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, _root_.mul_assoc] }

variable (k H) in
/-- The unit over the point, in the trivial family. -/
def unitPoint : pointBase k ⟶ (pointFamily k H).torsor.tot :=
  lift (pointSection k) 1

theorem unitPoint_over :
    (unitPoint k H).left ≫ (pointFamily k H).torsor.proj.left ≫
        (pointCurve k ⊗ pointBase k).hom = Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
  have h := Over.w (unitPoint k H ≫ (pointFamily k H).torsor.proj)
  rw [Over.comp_left, Category.assoc] at h
  exact h

/-- The translate of the unit is the point `g`. -/
theorem unitPoint_comp_translate (g : WithConv (H →ₐ[k] k)) :
    productPoint _ _ (unitPoint k H).left unitPoint_over g ≫ (pointFamily k H).torsor.schemeAct =
      (unitPoint k H).left ≫ (translate g).map.hom.left := by
  have e : lift (unitPoint k H) (Spec.mapMulEquiv g) ≫ (pointFamily k H).torsor.act =
      unitPoint k H ≫ (translate g).map.hom := by
    show lift (lift (pointSection k) 1) (Spec.mapMulEquiv g) ≫
        lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) =
      lift (pointSection k) 1 ≫ lift (fst (pointCurve k ⊗ pointBase k) _ ≫ (pointCurve k ◁ 𝟙 _))
        ((fst _ _ ≫ constantPoint g) * snd _ _)
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.comp_mul, constantPoint, pointSection]
  refine Eq.trans ?_ (congrArg CommaMorphism.left e)
  refine (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (pointFamily k H).torsor.act.left) ?_)
  refine Eq.trans ?_ (Over.lift_left (unitPoint k H) (Spec.mapMulEquiv g)).symm
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    exact (Category.comp_id _).trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    exact (Category.comp_id _).trans (pullback.lift_snd _ _ _).symm

/-- Along a translation, the value of the pulled back function at the unit is its value at `g`. -/
theorem pointOp_evalSection_totalPullback (g : WithConv (H →ₐ[k] k)) (V : FDComod.{u, u} k H)
    (s : equivariantSections (pointCurve k ⊗ pointBase k).hom (pointFamily k H).torsor.proj.left
      (pointFamily k H).torsor.schemeAct (pointFamily k H).torsor.schemeAct_proj V ⊤) :
    pointOp V g (evalSection _ _ V (unitPoint k H).left unitPoint_over
        ((totalPullback _ _ _ _ (pointCurve k ◁ (translate g).base).left (Over.w _)
          (translate g).map.hom.left
          (congrArg CommaMorphism.left (translate g).map.isPullback.w) ⊤).toLinearMap.rTensor V
            s.1)) =
      evalSection _ _ V (unitPoint k H).left unitPoint_over s.1 := by
  rw [evalSection_eq_pointOp _ _ _ (pointFamily k H).torsor.schemeAct_proj V
    (unitPoint k H).left unitPoint_over g s]
  exact congrArg (pointOp V g) (evalSection_pullback _ _ V _ _ _ _ _ _ _ _ _ unitPoint_over
    (unitPoint_comp_translate g).symm s.1)

omit [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] in
/-- A module locally free on the one-point scheme has a global frame. -/
theorem exists_frame_top {Y : Scheme.{u}} [Subsingleton Y] [Nonempty Y] {M : Y.Modules}
    (hM : M.IsVectorBundle) : ∃ (n : ℕ) (e : Fin n → Γ(M, ⊤)), IsFrame M e := by
  obtain ⟨U, hy, n, e, he⟩ := exists_frame_of_isVectorBundle hM (Classical.arbitrary Y)
  obtain rfl := eq_top_of_mem hy
  exact ⟨n, e, he⟩

theorem nonempty_total : Nonempty (DetCohomology.Total (pointCurve k).hom (pointBase k)) :=
  ⟨(pointSection k).left (Classical.arbitrary (PrimeSpectrum k))⟩

variable (V : FDComod.{u, u} k H)

/-- The bundle `V_P` of the trivial family. -/
abbrev pointBundle : (pointCurve k ⊗ pointBase k).left.Modules :=
  (pointFamily k H).torsor.associatedBundle V

/-- The value at the unit of a global section of the bundle of the trivial family. -/
def unitValue (s : Γ(pointBundle V, ⊤)) : V :=
  evalSection _ _ V (unitPoint k H).left unitPoint_over
    (show equivariantSections (pointCurve k ⊗ pointBase k).hom (pointFamily k H).torsor.proj.left
      (pointFamily k H).torsor.schemeAct (pointFamily k H).torsor.schemeAct_proj V ⊤ from s).1

/-- The comparison of the bundle of the family along a map of the family over itself. -/
abbrev pointComparison (φ : pointFamily k H ⟶ pointFamily k H) :
    pointBundle V ⟶
      (Scheme.Modules.pushforward (pointCurve k ◁ φ.base).left).obj (pointBundle V) :=
  (associatedBundleComparison (pointCurve k ⊗ pointBase k).hom (pointCurve k ⊗ pointBase k).hom
    (pointFamily k H).torsor.proj.left (pointFamily k H).torsor.proj.left
    (pointFamily k H).torsor.schemeAct (pointFamily k H).torsor.schemeAct_proj
    (pointFamily k H).torsor.schemeAct (pointFamily k H).torsor.schemeAct_proj
    (pointCurve k ◁ φ.base).left (Over.w _) φ.map.hom.left
    (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)).app V

variable {V} in
/-- A map of the family over itself on pulled back sections. -/
theorem associatedBundleMap_app_top (φ : pointFamily k H ⟶ pointFamily k H)
    (s : Γ(pointBundle V, ⊤))
    (x : Γ((Scheme.Modules.pullback (totalMap (pointCurve k).hom φ.base)).obj
      (pointBundle V), ⊤))
    (hx : ((Scheme.Modules.pullbackCongr (whiskerLeft_left_eq_totalMap φ.base)).inv.app
        (pointBundle V)).app ⊤ x =
      Scheme.Modules.pullbackSec (pointCurve k ◁ φ.base).left (pointBundle V) ⊤ s) :
    (associatedBundleMap V φ).app ⊤ x =
      Scheme.Modules.topOfPushforward _ _ ((pointComparison V φ).app ⊤ s) :=
  Scheme.Modules.app_top_eq_topOfPushforward (whiskerLeft_left_eq_totalMap φ.base) rfl s x hx

variable {V} in
/-- The identity leaves sections alone. -/
theorem comparison_id_app (s : Γ(pointBundle V, ⊤)) :
    Scheme.Modules.topOfPushforward _ _ ((pointComparison V (𝟙 _)).app ⊤ s) = s := by
  refine Subtype.ext ?_
  change (totalPullback _ _ _ _ _ _ _ _ ⊤).toLinearMap.rTensor V _ = _
  generalize Subtype.val (p := fun z => z ∈ equivariantSections (pointCurve k ⊗ pointBase k).hom
    (pointFamily k H).torsor.proj.left (pointFamily k H).torsor.schemeAct
    (pointFamily k H).torsor.schemeAct_proj V ⊤) s = z
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  | tmul a v => exact congrArg (· ⊗ₜ[k] v) (overMap_id a)

/-- The comparison of a translation is that of the identity followed by an automorphism that
multiplies values at the unit by the inverse of `g`. -/
theorem exists_translateEndo (g : WithConv (H →ₐ[k] k)) :
    ∃ ψ : pointBundle V ⟶ pointBundle V, IsIso ψ ∧
      associatedBundleMap V (translate g) =
        associatedBundleMap V (𝟙 (pointFamily k H)) ≫ ψ ∧
      ∀ s, pointOp V g (unitValue V (ψ.app ⊤ s)) = unitValue V s := by
  have h₁ := isIso_associatedBundleMap V (𝟙 (pointFamily k H))
  let ψ : pointBundle V ⟶ pointBundle V :=
    @inv _ _ _ _ (associatedBundleMap V (𝟙 (pointFamily k H))) h₁ ≫
      associatedBundleMap V (translate g)
  have hψ : associatedBundleMap V (translate g) =
      associatedBundleMap V (𝟙 (pointFamily k H)) ≫ ψ :=
    (@IsIso.hom_inv_id_assoc _ _ _ _ _ h₁ _ _).symm
  refine ⟨ψ, IsIso.comp_isIso' inferInstance (isIso_associatedBundleMap V _), hψ, fun s => ?_⟩
  let j := (Scheme.Modules.pullbackCongr (whiskerLeft_left_eq_totalMap
    (𝟙 (pointFamily k H) : pointFamily k H ⟶ pointFamily k H).base)).inv.app (pointBundle V)
  have hj : IsIso (j.app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (j.app ⊤)).2
    (Scheme.Modules.pullbackSec (pointCurve k ◁ (translate g).base).left (pointBundle V) ⊤ s)
  have e₁ : (associatedBundleMap V (𝟙 (pointFamily k H))).app ⊤ x = s :=
    (associatedBundleMap_app_top (𝟙 _) s x hx).trans (comparison_id_app s)
  have e₂ : ψ.app ⊤ s = (associatedBundleMap V (translate g)).app ⊤ x := by
    rw [hψ, ← e₁]
    rfl
  rw [e₂, associatedBundleMap_app_top (translate g) s x hx]
  exact pointOp_evalSection_totalPullback g V s

/-- A matrix of an automorphism that multiplies values at the unit by the inverse of `g` has
determinant inverse to that of `g`. -/
theorem det_mul_eval_eq_one {n : ℕ} (e : Fin n → Γ(pointBundle V, ⊤))
    (b : Module.Basis (Fin n) k V) (hb : ∀ i, b i = unitValue V (e i))
    (ψ : pointBundle V ⟶ pointBundle V) (g : WithConv (H →ₐ[k] k))
    (hψ : ∀ s, pointOp V g (unitValue V (ψ.app ⊤ s)) = unitValue V s)
    (M : Matrix (Fin n) (Fin n) Γ(pointCurve k ⊗ pointBase k |>.left, ⊤))
    (hM : ∀ i, ψ.app ⊤ (e i) = ∑ j, M j i • e j)
    (χ : Γ(pointCurve k ⊗ pointBase k |>.left, ⊤) →+* k)
    (hχ : ∀ r s, unitValue V (r • s) = χ r • unitValue V s) :
    LinearMap.det (pointOp V g) * χ M.det = 1 := by
  have hadd : ∀ s t, unitValue V (s + t) = unitValue V s + unitValue V t := fun s t =>
    map_add (evalSection _ _ V (unitPoint k H).left unitPoint_over) _ _
  let ev : Γ(pointBundle V, ⊤) →+ V := AddMonoidHom.mk' (unitValue V) hadd
  have hmat : LinearMap.toMatrix b b (pointOp V g) * M.map χ = 1 := by
    refine Matrix.ext fun l i => ?_
    have h := hψ (e i)
    rw [hM, ← hb i, show unitValue V (∑ j, M j i • e j) = ∑ j, χ (M j i) • b j from
      (map_sum ev _ _).trans (Finset.sum_congr rfl fun j _ => (hχ _ _).trans (by rw [hb])),
      map_sum] at h
    have h' := congrArg (fun v => b.repr v l) h
    simp only [map_smul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at h'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [LinearMap.toMatrix_apply, mul_comm, eq_comm] using h'
  rw [← LinearMap.det_toMatrix b, RingHom.map_det, ← Matrix.det_mul]
  exact (congrArg Matrix.det hmat).trans Matrix.det_one

/-- The value at the point of a function on the product. -/
def pointValue : Γ(pointCurve k ⊗ pointBase k |>.left, ⊤) →+* k :=
  (pointEval (pointCurve k ⊗ pointBase k).hom (pointFamily k H).torsor.proj.left
    (unitPoint k H).left unitPoint_over).toRingHom.comp
      ((pointFamily k H).torsor.proj.left.app ⊤).hom

theorem unitValue_smul (r : Γ(pointCurve k ⊗ pointBase k |>.left, ⊤)) (s : Γ(pointBundle V, ⊤)) :
    unitValue V (r • s) = pointValue (H := H) r • unitValue V s :=
  evalSection_smul _ _ _ _ _ _ _

/-- The value at the point of a function pulled back from the base. -/
theorem pointValue_pullFunction (d : Γ((pointBase k).left, ⊤)) :
    pointValue (H := H)
        ((pullback.snd (𝟙 (Spec (CommRingCat.of k))) (pointBase k).hom).app ⊤ d) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom d := by
  let f := (pointCurve k ⊗ pointBase k).hom
  let π := (pointFamily k H).torsor.proj.left
  have hf : f = pullback.snd (𝟙 (Spec (CommRingCat.of k))) (pointBase k).hom :=
    pullback.condition.trans ((congrArg (pullback.snd (𝟙 (Spec (CommRingCat.of k)))
      (pointBase k).hom ≫ ·) (Spec.map_id (CommRingCat.of k))).trans (Category.comp_id _))
  refine Eq.trans (congrArg (pointEval f π _ unitPoint_over) ?_)
    ((pointEval f π (unitPoint k H).left unitPoint_over).commutes
      ((Scheme.ΓSpecIso (CommRingCat.of k)).hom d))
  show π.app ⊤ ((pullback.snd (𝟙 (Spec (CommRingCat.of k))) (pointBase k).hom).app ⊤ d) =
    (π ≫ f).appLE ⊤ (π ⁻¹ᵁ ⊤) le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv
      ((Scheme.ΓSpecIso (CommRingCat.of k)).hom d))
  rw [← hf]
  exact (ConcreteCategory.congr_hom ((Scheme.Hom.comp_app π f ⊤).symm.trans
    (Scheme.Hom.app_eq_appLE (f := π ≫ f))) d).trans
      (congrArg _ (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of k)) d).symm)

/-- A translation acts on a frame of the bundle by a matrix of determinant inverse to that of
`g`. -/
theorem exists_matrix_translate (g : WithConv (H →ₐ[k] k)) :
    ∃ (ψ : pointBundle V ⟶ pointBundle V) (e : Fin (Module.finrank k V) → Γ(pointBundle V, ⊤))
      (M : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V))
        Γ((pointBase k).left, ⊤)),
      IsIso ψ ∧ associatedBundleMap V (translate g) =
        associatedBundleMap V (𝟙 (pointFamily k H)) ≫ ψ ∧ IsFrame (pointBundle V) e ∧
      (∀ i, ψ.app ⊤ (e i) = ∑ j, DetCohomology.PointCurve.pullFunction (M j i) • e j) ∧
      LinearMap.det (pointOp V g) * (Scheme.ΓSpecIso (CommRingCat.of k)).hom M.det = 1 := by
  have : Subsingleton (pointCurve k ⊗ (pointFamily k H).base).left :=
    subsingleton_total (k := k) (pointBase k)
  have : Nonempty (pointCurve k ⊗ (pointFamily k H).base).left := nonempty_total (k := k)
  obtain ⟨U, e, hy, he⟩ := (isTorsorAction (pointFamily k H)).exists_frame V
    (Classical.arbitrary _)
  obtain rfl := eq_top_of_mem hy
  have heF : IsFrame (pointBundle V) (fun i => (show Γ(pointBundle V, ⊤) from e i)) :=
    fun W hW => by
    obtain ⟨b, hb⟩ := SquareRoot.exists_basis_of_frame (pointCurve k ⊗ pointBase k).hom _
      (pointFamily k H).torsor.schemeAct (pointFamily k H).torsor.schemeAct_proj
      (isTorsorAction (pointFamily k H)).existsUnique_toTotal
      (SquareRoot.span_equivariantRes _ _ _ (pointFamily k H).torsor.schemeAct_proj he hW)
    convert! b.equivFun.symm.bijective using 1
    funext c
    rw [Module.Basis.equivFun_symm_apply, hb]
    rfl
  obtain ⟨b, hb⟩ := exists_basis_evalSection _ _ (pointFamily k H).torsor.schemeAct
    (pointFamily k H).torsor.schemeAct_proj V (unitPoint k H).left unitPoint_over e he
  obtain ⟨ψ, hψiso, hψ, hval⟩ := exists_translateEndo V g
  let p := pullback.snd (𝟙 (Spec (CommRingCat.of k))) (pointBase k).hom
  have hp : Function.Bijective (p.app ⊤) := ConcreteCategory.bijective_of_isIso _
  choose N hN using fun i => ((Function.Bijective.comp (heF ⊤ le_rfl)
    (Equiv.arrowCongr (Equiv.refl (Fin _)) (Equiv.ofBijective _ hp)).bijective).2
      (ψ.app ⊤ (show Γ(pointBundle V, ⊤) from e i)))
  let M : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) Γ((pointBase k).left, ⊤) :=
    fun j i => N i j
  have hM : ∀ i, ψ.app ⊤ (show Γ(pointBundle V, ⊤) from e i) =
      ∑ j, DetCohomology.PointCurve.pullFunction (M j i) • (show Γ(pointBundle V, ⊤) from e j) :=
    fun i => (hN i).symm.trans (Finset.sum_congr (s₁ := Finset.univ) rfl
      fun (j : Fin (Module.finrank k V)) _ => congrArg (fun z : Γ(pointBundle V, ⊤) =>
        DetCohomology.PointCurve.pullFunction (M j i) • z) (Scheme.Modules.res_self _))
  refine ⟨ψ, _, M, hψiso, hψ, heF, hM, ?_⟩
  have h := det_mul_eval_eq_one V _ b hb ψ g hval
    (M.map fun r => DetCohomology.PointCurve.pullFunction r) hM (pointValue (H := H))
    (unitValue_smul V)
  rwa [show (M.map fun r => DetCohomology.PointCurve.pullFunction r).det = (p.app ⊤).hom M.det
    from (RingHom.map_det _ _).symm, pointValue_pullFunction] at h


end ClassicalLanglands.Bun
