import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.DModule.TransferImmersion
import Canon.Lemmas.ClassicalLanglands.DModule.TransferSheaf
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.OverInverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RestrictionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TopBimoduleTransferClosedTranslate
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftFibreChart
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferProjection

/-!
# Charts adapted to an immersion and the two transfer bimodules

In a chart of `Y` with coordinates adapted to an immersion `f : X ⟶ Y` of smooth schemes the
pullback of functions is a section of `D_{X→Y}`, and in the frames of top forms one of `D_{Y←X}`.
Near every point each operator of `X` has a common translate on the two, an operator of `Y`
commuting with the equations of `X`.

## Main definitions

* `ClassicalLanglands.SixOperations.ImmersionChart`: the charts.

## Main results

* `ClassicalLanglands.SixOperations.ImmersionChart.exists_isCommonTranslate`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands.SixOperations

attribute [local instance] sectionsAlgebra

open ClassicalLanglands.SixOperations.SheafRightQuotient RelativeBimodule

section Rings

/-- The ring of a subalgebra is that of the ring object which it gives. -/
private theorem toRing_heq {R : RingCat.{u}} {A B : Type u} [CommRing A] [Ring B] [Algebra A B]
    {S : Subalgebra A B} (h : R = RingCat.of S) : HEq S.toRing (inferInstance : Ring R) := by
  subst h; rfl

/-- The semiring of a subalgebra is that of the ring object which it gives. -/
private theorem toSemiring_heq {R : RingCat.{u}} {A B : Type u} [CommRing A] [Ring B] [Algebra A B]
    {S : Subalgebra A B} (h : R = RingCat.of S) :
    HEq S.toSemiring (inferInstance : Ring R).toSemiring := by subst h; rfl

/-- The images of two elements of a commutative ring commute. -/
private theorem commute_of_map {A D : Type*} [CommSemiring A] {s : NonAssocSemiring D}
    [r : Ring D] (h : s = r.toSemiring.toNonAssocSemiring) (φ : @RingHom A D _ s) {a b : A}
    {x y : D} (hx : φ a = x) (hy : φ b = y) : Commute x y := by
  subst h hx hy; exact (Commute.all a b).map φ

/-- The operators of a frame commute with the functions which their derivations kill. -/
private theorem commute_of_der_eq_zero {A D : Type*} [CommRing A] {s : Ring D} [r : Ring D]
    (h : s = r) {n : ℕ} (Φ : @DifferentialFrame A D _ s n) {i : Fin n} {a : A}
    (ha : @DifferentialFrame.der A D _ s n Φ i a = 0) {x y : D}
    (hx : @DifferentialFrame.op A D _ s n Φ i = x)
    (hy : @DifferentialFrame.coeff A D _ s n Φ a = y) : Commute x y := by
  subst h hx hy
  have h := Φ.op_coeff i a
  rwa [ha, map_zero, add_zero] at h

/-- A relation between two rings which is closed under sums and products holds for all elements if
it holds for the functions and the operators of a frame. -/
private theorem exists_of_frame {A D R : Type*} [CommRing A] {s : Ring D} [r : Ring D] [Ring R]
    (h : s = r) {n : ℕ} (Φ : @DifferentialFrame A D _ s n) {T : D → R → Prop}
    (hadd : ∀ x x' b b', T x b → T x' b' → T (x + x') (b + b'))
    (hmul : ∀ x x' b b', T x b → T x' b' → T (x * x') (b * b'))
    (hC : ∀ a, ∃ b, T (@DifferentialFrame.coeff A D _ s n Φ a) b)
    (hop : ∀ i, ∃ b, T (@DifferentialFrame.op A D _ s n Φ i) b) (x : D) : ∃ b, T x b := by
  subst h
  obtain ⟨p, rfl⟩ := Φ.nf.surjective x
  induction p using MvPolynomial.induction_on with
  | C a => rw [DifferentialFrame.nf_C]; exact hC a
  | add p q hp hq =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨b', hb'⟩ := hq
    exact ⟨_, by rw [map_add]; exact hadd _ _ _ _ hb hb'⟩
  | mul_X p i hp =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨b', hb'⟩ := hop i
    exact ⟨_, by rw [DifferentialFrame.nf_mul_X]; exact hmul _ _ _ _ hb hb'⟩

/-- A relation between two rings which is closed under products and inverses holds for the
functions of a localisation if it holds for those which come from the ring before it. -/
private theorem exists_of_localization {A₀ A B D R : Type*} [CommRing A₀] [CommRing A]
    [CommRing B] [Ring D] [Ring R] {T : D → R → Prop}
    (hmul : ∀ x x' b b', T x b → T x' b' → T (x * x') (b * b'))
    (hinv : ∀ x x' b b', T x b → x * x' = 1 → x' * x = 1 → b * b' = 1 → b' * b = 1 → T x' b')
    (ψ : A →+* D) (φ : B →+* R) (ρ : A₀ →+* A) (σ : A₀ →+* B) (hT : ∀ a, T (ψ (ρ a)) (φ (σ a)))
    {g : A₀} (hσ : IsUnit (σ g)) (hρ : IsUnit (ρ g))
    (hloc : ∀ a, ∃ a₀ n, a * ρ (g ^ n) = ρ a₀) (a : A) : ∃ b, T (ψ a) b := by
  obtain ⟨a₀, n, ha⟩ := hloc a
  obtain ⟨u, hu⟩ := (map_pow ρ g n).symm ▸ hρ.pow n
  obtain ⟨v, hv⟩ := (map_pow σ g n).symm ▸ hσ.pow n
  have h₁ := hinv _ (ψ ↑u⁻¹) _ (φ ↑v⁻¹) (hT (g ^ n))
    (by rw [← hu, ← map_mul, Units.mul_inv, map_one])
    (by rw [← hu, ← map_mul, Units.inv_mul, map_one])
    (by rw [← hv, ← map_mul, Units.mul_inv, map_one])
    (by rw [← hv, ← map_mul, Units.inv_mul, map_one])
  exact ⟨_, by
    rw [show a = ρ a₀ * ↑u⁻¹ from (Units.eq_mul_inv_iff_mul_eq u).2 (hu ▸ ha), map_mul]
    exact hmul _ _ _ _ (hT a₀) h₁⟩

end Rings

section Germs

variable {X Y : TopCat.{u}} {f : X ⟶ Y}

/-- The germs of commuting sections commute. -/
private theorem commute_toGerms {P : TopCat.Presheaf RingCat.{u} Y} {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) {a b : P.obj (op V)} (hab : Commute a b) :
    Commute (show (inverseImageRing f P).obj.obj (op U) from toGerms h a)
      (resRing (inverseImageRing f P) (le_refl U) (toGerms h b)) :=
  Subtype.ext (funext fun x => (hab.map (germHom P (f x.1) (h x.2))).eq)

/-- The germs of sections, as a map to the sections of the inverse image. -/
private def toInverseImage {P : TopCat.Presheaf RingCat.{u} Y} {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) : P.obj (op V) →+* (inverseImageRing f P).obj.obj (op U) :=
  toGerms h

/-- The ring of the sections of a presheaf of rings. -/
private abbrev ringOn {X : TopCat.{u}} (P : TopCat.Presheaf RingCat.{u} X) (U : Opens X) :
    Ring (P.obj (op U)) := inferInstance

/-- Every section of a ring with a frame has a common translate if the operators of the frame have
one and the functions of the frame are localised from functions which have one. -/
private theorem exists_isCommonTranslate_of_frame
    {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {P : TopCat.Presheaf RingCat.{u} Y} {U W : Opens X} {V V' : Opens Y} {d n : ℕ}
    {T : RelativeBimodule (𝟙 X) (inverseImageRing f P).obj S.obj}
    {T' : RelativeBimodule (𝟙 X) S.obj (inverseImageRing f P).obj}
    {a : Fin d → (inverseImageRing f P).obj.obj (op U)} {e : T.carrier.obj (op U)}
    {e' : T'.carrier.obj (op U)} (hW : W ≤ U) (hUV : U ≤ (Opens.map f).obj V) (hV : V' ≤ V)
    (hWV : W ≤ (Opens.map f).obj V') {A₀ A B : Type*} [CommRing A₀] [CommRing A] [CommRing B]
    {s : Ring (S.obj.obj (op W))} (hs : s = ringOn S.obj W)
    (Φ : @DifferentialFrame A (S.obj.obj (op W)) _ s n) {s' : Semiring (P.obj (op V'))}
    (hs' : s' = (ringOn P V').toSemiring)
    (μ : @RingHom B (P.obj (op V')) _ s'.toNonAssocSemiring) (ρ : A₀ →+* A) (σ : A₀ →+* B)
    (t : A₀ → S.obj.obj (op U)) (b : A₀ → P.obj (op V))
    (ht : ∀ x, resRing S hW (t x) = @DifferentialFrame.coeff A _ _ s n Φ (ρ x))
    (hb : ∀ x, P.map (homOfLE hV).op (b x) = μ (σ x))
    (hT : ∀ x, IsCommonTranslate (T := T) (T' := T') a e e' le_rfl (t x) (toGerms hUV (b x)))
    {g : A₀} (hσ : IsUnit (σ g)) (hρ : IsUnit (ρ g)) (hloc : ∀ x, ∃ x₀ n, x * ρ (g ^ n) = ρ x₀)
    (hop : ∀ i, ∃ y, IsCommonTranslate (T := T) (T' := T') a e e' hW
      (@DifferentialFrame.op A _ _ s n Φ i) y) (x : S.obj.obj (op W)) :
    ∃ y, IsCommonTranslate (T := T) (T' := T') a e e' hW x y := by
  subst hs hs'
  refine exists_of_frame rfl Φ (fun _ _ _ _ h h' => h.add h') (fun _ _ _ _ h h' => h.mul h')
    (exists_of_localization (T := IsCommonTranslate (T := T) (T' := T') a e e' hW)
      (fun _ _ _ _ h h' => h.mul h')
      (fun _ _ _ _ h h₁ h₂ h₃ h₄ => h.inverse h₁ h₂ h₃ h₄) Φ.coeff
      ((toInverseImage hWV).comp μ) ρ σ (fun x => ?_)
      hσ hρ hloc) hop x
  refine Eq.mp (congrArg₂ (IsCommonTranslate a e e' hW) (ht x) ?_) ((hT x).res hW)
  refine Subtype.ext (funext fun z => ?_)
  exact (TopCat.Presheaf.germ_res_apply P (homOfLE hV) _ (hWV z.2) (b x)).symm.trans
    (congrArg (germHom P _ (hWV z.2)) (hb x))

end Germs

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The two rings of the operators on an open agree. -/
private theorem operators_toRing (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    (differentialOperatorsOn X U).toRing =
      (inferInstance : Ring ((differentialOperatorSheaf X).obj.obj (op U))) :=
  eq_of_heq (toRing_heq (rfl : (differentialOperatorSheaf X).obj.obj (op U) =
    RingCat.of (differentialOperatorsOn X U)))

/-- The two semirings of the operators on an open agree. -/
private theorem operators_toSemiring (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    (differentialOperatorsOn X U).toSemiring =
      (inferInstance : Ring ((differentialOperatorSheaf X).obj.obj (op U))).toSemiring :=
  eq_of_heq (toSemiring_heq (rfl : (differentialOperatorSheaf X).obj.obj (op U) =
    RingCat.of (differentialOperatorsOn X U)))

/-- An affine chart of `Y` off the boundary of `X` with `r + d` coordinates, of which the last `d`
generate the functions vanishing on `X`. -/
structure ImmersionChart (f : X ⟶ Y) [IsImmersion f.left] (r d : ℕ) where
  /-- The open of the target. -/
  target : Y.left.Opens
  isAffineOpen_target : IsAffineOpen target
  target_le : target ≤ f.left.coborderRange
  /-- The coordinates of the target. -/
  coord : CoordinateSystem k Γ(Y.left, target) (Fin r ⊕ Fin d)
  ker_eq : RingHom.ker (preimageSections f target) = coord.subspaceIdeal

namespace ImmersionChart

variable {f : X ⟶ Y} [IsImmersion f.left] {r d : ℕ} (c : ImmersionChart f r d)

/-- The open of the source. -/
abbrev source : X.left.Opens := f.left ⁻¹ᵁ c.target

/-- The equations of `X` in the chart, as operators. -/
def equations (l : Fin d) : (differentialOperatorSheaf Y).obj.obj (op c.target) :=
  mulOn Y c.target (c.coord.coord (.inr l))

/-- The equations commute. -/
theorem commute_equations (l l' : Fin d) : Commute (c.equations l) (c.equations l') :=
  commute_of_map (D := (differentialOperatorSheaf Y).obj.obj (op c.target))
    (congrArg (fun s => s.toNonAssocSemiring) (operators_toSemiring Y c.target))
    (mulOn Y c.target) rfl rfl

/-- The pullbacks of the equations, in `f⁻¹D_Y` on the chart. -/
abbrev pulledEquations :
    Fin d → (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj
      (op c.source) :=
  pullSections (R := differentialOperatorSheaf Y) (le_refl c.source) c.equations

variable [CharZero k]

/-- The frame of the target. -/
abbrev targetFrame : DifferentialFrame Γ(Y.left, c.target)
    (differentialOperatorsOn Y c.target) (r + d) :=
  differentialFrameOn Y c.isAffineOpen_target (c.coord.reindex finSumFinEquiv)

/-- The tangent derivations commute with the equations. -/
theorem commute_op_equations (i : Fin r) (l : Fin d) :
    Commute (show (differentialOperatorSheaf Y).obj.obj (op c.target) from
      c.targetFrame.op (Fin.castAdd d i)) (c.equations l) := by
  have hd : c.targetFrame.der (Fin.castAdd d i) (c.coord.coord (.inr l)) = 0 := by
    refine (Derivation.congr_fun (c.coord.deriv_reindex finSumFinEquiv _) _).trans ?_
    rw [finSumFinEquiv_symm_apply_castAdd, CoordinateSystem.deriv_coord, if_neg]
    simp
  exact commute_of_der_eq_zero (operators_toRing Y c.target) c.targetFrame hd rfl
    (coe_differentialFrameOn_coeff Y c.isAffineOpen_target (c.coord.reindex finSumFinEquiv) _)

omit [CharZero k] in
theorem isAffineOpen_source : IsAffineOpen c.source :=
  isAffineOpen_preimage_of_le_coborderRange f c.isAffineOpen_target c.target_le

omit [CharZero k] in
theorem surjective_preimage : Function.Surjective (preimageSections f c.target) :=
  surjective_preimageSections f c.isAffineOpen_target c.target_le

/-- The coordinates of the source. -/
def sourceCoord : CoordinateSystem k Γ(X.left, c.source) (Fin r) :=
  (exists_coordinateSystem_deriv f c.coord c.surjective_preimage c.ker_eq).choose

omit [CharZero k] in
/-- The coordinate derivations of the source are those of the target along `X`. -/
theorem deriv_preimageSections (i : Fin r) (a : Γ(Y.left, c.target)) :
    c.sourceCoord.deriv i (preimageSections f c.target a) =
      preimageSections f c.target (c.coord.deriv (.inl i) a) :=
  (exists_coordinateSystem_deriv f c.coord c.surjective_preimage c.ker_eq).choose_spec i a

/-- The frame of the source. -/
abbrev sourceFrame : DifferentialFrame Γ(X.left, c.source)
    (differentialOperatorsOn X c.source) r :=
  differentialFrameOn X c.isAffineOpen_source c.sourceCoord

variable [Smooth X.hom] [Smooth Y.hom]

omit [CharZero k] [Smooth Y.hom] in
theorem source_le_dimensionLocus : c.source ≤ dimensionLocus X r :=
  have : Algebra.Smooth k Γ(X.left, c.source) := smooth_sections (k := k) c.isAffineOpen_source
  le_dimensionLocus_of_coordinateSystem c.isAffineOpen_source c.sourceCoord

omit [CharZero k] [Smooth X.hom] in
theorem target_le_dimensionLocus : c.target ≤ dimensionLocus Y (r + d) :=
  have : Algebra.Smooth k Γ(Y.left, c.target) := smooth_sections (k := k) c.isAffineOpen_target
  le_dimensionLocus_of_coordinateSystem c.isAffineOpen_target (c.coord.reindex finSumFinEquiv)

/-- The generator of `D_{Y←X}`: the pullback of functions in the frames of top forms. -/
abbrev leftGenerator : (transferBimoduleLeft f).carrier.obj (op c.source) :=
  transferImmersionGenerator f c.coord c.isAffineOpen_target c.isAffineOpen_source c.sourceCoord
    c.source_le_dimensionLocus c.target_le_dimensionLocus

/-- `D_{X→Y}` over `f⁻¹D_Y`. -/
abbrev rightBimodule (f : X ⟶ Y) : RelativeBimodule (𝟙 X.left.toTopCat)
    (differentialOperatorSheaf X).obj
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj :=
  (transferBimodule f).overInverseImage (isSheaf_transferBimodule f)

/-- The common translates on the chart, relative to the equations. -/
abbrev Translates {W : X.left.Opens} (hW : W ≤ c.source)
    (s : (differentialOperatorSheaf X).obj.obj (op W))
    (b : (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj (op W)) : Prop :=
  IsCommonTranslate (T := transferBimoduleLeft f) (T' := rightBimodule f) c.pulledEquations
    c.leftGenerator (pullbackOperator f c.source) hW s b

omit [CharZero k] [IsImmersion f.left] [Smooth X.hom] [Smooth Y.hom] in
/-- The value of a translate of a section of `D_{X→Y}` by an operator of the target. -/
theorem rightMul_toGerms_apply {V : Y.left.Opens} {W : X.left.Opens} (hW : W ≤ f.left ⁻¹ᵁ V)
    (P : differentialOperatorsOn Y V) (φ : (functionSetting f).operators W) (a : Γ(Y.left, V)) :
    ((rightBimodule f).rightMul
        (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) hW P) φ).1
        ⟨(V, W), le_rfl, hW⟩ a =
      φ.1 ⟨(V, W), le_rfl, hW⟩ (P.1 ⟨V, le_rfl⟩ a) :=
  (congrArg (fun ψ : (functionSetting f).operators W => ψ.1 ⟨(V, W), le_rfl, hW⟩ a)
    ((transferBimodule f).overInverseImage_act_toGerms (isSheaf_transferBimodule f)
      (fun _ hy => hy) hW P φ)).trans (by
    refine (transferPrecompose_apply f hW P φ ⟨(V, W), le_rfl, hW⟩ a).trans ?_
    rw [← P.2.1 ⟨V, le_rfl⟩ ⟨V ⊓ V, inf_le_right⟩ inf_le_left]
    exact (φ.2.1 _ (OperatorSetting.shrink hW _) inf_le_left le_rfl _).symm.trans
      (restrictSections_self X _ _))

omit [CharZero k] [IsImmersion f.left] [Smooth X.hom] [Smooth Y.hom] in
/-- Operators of the target and of the source agree on the pullback of functions if their values
on functions do. -/
theorem smul_pullbackOperator_eq {V : Y.left.Opens} (hV : IsAffineOpen V)
    (s : differentialOperatorsOn X (f.left ⁻¹ᵁ V)) (P : differentialOperatorsOn Y V)
    (h : ∀ a, s.1 ⟨f.left ⁻¹ᵁ V, le_rfl⟩ (preimageSections f V a) =
      preimageSections f V (P.1 ⟨V, le_rfl⟩ a)) :
    (show (differentialOperatorSheaf X).obj.obj (op (f.left ⁻¹ᵁ V)) from s) •
        (show (rightBimodule f).carrier.obj (op (f.left ⁻¹ᵁ V)) from pullbackOperator f _) =
      (rightBimodule f).rightMul
        (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) le_rfl P)
        (pullbackOperator f (f.left ⁻¹ᵁ V)) := by
  refine functionSetting_ext_affine f hV le_rfl (LinearMap.ext fun a => ?_)
  exact (transferLeftAction_pullbackOperator_apply f le_rfl s a).trans
    ((h a).trans (rightMul_toGerms_apply le_rfl P (pullbackOperator f _) a).symm)

omit [CharZero k] [IsImmersion f.left] [Smooth X.hom] [Smooth Y.hom] in
/-- The pullback of functions restricts to itself. -/
theorem res_pullbackOperator {W W' : X.left.Opens} (h : W' ≤ W) :
    (rightBimodule f).res (homOfLE h) (pullbackOperator f W) = pullbackOperator f W' :=
  OperatorSetting.operators_ext fun _ _ => rfl

/-- Common translates on the chart itself from the values on functions. -/
theorem translates_of_apply (s : differentialOperatorsOn X c.source)
    (P : differentialOperatorsOn Y c.target)
    (hP : ∀ l, Commute (show (differentialOperatorSheaf Y).obj.obj (op c.target) from P)
      (c.equations l))
    (hleft : operatorScalar f (operatorsToPushforward f) P • c.leftGenerator =
      ClassicalLanglands.rightAction f (transferBimoduleLeft f) s c.leftGenerator)
    (hright : ∀ a, s.1 ⟨c.source, le_rfl⟩ (preimageSections f c.target a) =
      preimageSections f c.target (P.1 ⟨c.target, le_rfl⟩ a)) :
    c.Translates le_rfl s
      (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) le_rfl P) where
  commute l := commute_toGerms (le_refl c.source) (hP l)
  rightMul_eq := by
    rw [show homOfLE (le_refl c.source) = 𝟙 c.source from rfl,
      (transferBimoduleLeft f).res_id]
    exact hleft.symm
  smul_eq := by
    rw [res_pullbackOperator]
    exact smul_pullbackOperator_eq c.isAffineOpen_target s P hright

/-- A function of the target is the common translate of its restriction to `X`. -/
theorem translates_mulOn (a : Γ(Y.left, c.target)) :
    c.Translates le_rfl (mulOn X c.source (preimageSections f c.target a))
      (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) le_rfl
        (mulOn Y c.target a)) :=
  c.translates_of_apply _ _
    (fun _ => commute_of_map (D := (differentialOperatorSheaf Y).obj.obj (op c.target))
      (congrArg (fun s => s.toNonAssocSemiring) (operators_toSemiring Y c.target))
      (mulOn Y c.target) rfl rfl)
    (smul_transferImmersionGenerator f c.coord c.isAffineOpen_target c.isAffineOpen_source
      c.sourceCoord c.source_le_dimensionLocus c.target_le_dimensionLocus a)
    fun s => by
      change restrictSections X le_rfl (preimageSections f c.target a) *
          preimageSections f c.target s =
        preimageSections f c.target (restrictSections Y le_rfl a * s)
      rw [restrictSections_self, restrictSections_self, map_mul]

/-- A tangent derivation of the target is the common translate of the one of the source. -/
theorem translates_op (i : Fin r) :
    c.Translates le_rfl (c.sourceFrame.op i)
      (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) le_rfl
        (c.targetFrame.op (Fin.castAdd d i))) := by
  have key : ∀ a, (c.sourceFrame.op i).1 ⟨c.source, le_rfl⟩ (preimageSections f c.target a) =
      preimageSections f c.target (c.coord.deriv (.inl i) a) := fun a =>
    (differentialFrameOn_op_apply X c.isAffineOpen_source c.sourceCoord i _).trans
      (c.deriv_preimageSections i a)
  refine c.translates_of_apply _ _ (c.commute_op_equations i)
    (op_smul_transferImmersionGenerator f c.coord c.surjective_preimage c.isAffineOpen_target
      c.isAffineOpen_source c.sourceCoord c.source_le_dimensionLocus c.target_le_dimensionLocus
      c.deriv_preimageSections i _ fun a => ?_) fun a => (key a).trans ?_
  · rw [evalOperators_apply]
    exact key a
  · rw [differentialFrameOn_op_apply, c.coord.deriv_reindex, finSumFinEquiv_symm_apply_castAdd]

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- Near each point there are basic opens of the chart inside given opens. -/
theorem exists_basicOpen_preimage_le {W : X.left.Opens} {V : Y.left.Opens} {x : X.left}
    (hxc : x ∈ c.source) (hxW : x ∈ W) (hxV : f.left x ∈ V) :
    ∃ g : Γ(Y.left, c.target), f.left x ∈ Y.left.basicOpen g ∧ Y.left.basicOpen g ≤ V ∧
      f.left ⁻¹ᵁ Y.left.basicOpen g ≤ W := by
  obtain ⟨O, hO, hOW⟩ := f.left.isEmbedding.toIsInducing.isOpen_iff.1 W.isOpen
  obtain ⟨g, hg, hxg⟩ := c.isAffineOpen_target.exists_basicOpen_le
    (V := V ⊓ ⟨O, hO⟩) ⟨f.left x, hxV, show x ∈ f.left.base ⁻¹' O from hOW.symm ▸ hxW⟩ hxc
  exact ⟨g, hxg, hg.trans inf_le_left, fun y hy => hOW.subset (hg hy).2⟩

/-- Every operator on a basic open of the chart has a common translate. -/
private theorem exists_translates_basicOpen {g : Γ(Y.left, c.target)} {g' : Γ(X.left, c.source)}
    (hg : preimageSections f c.target g = g')
    (hgD : X.left.basicOpen g' ≤ f.left ⁻¹ᵁ Y.left.basicOpen g)
    (s : (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen g'))) :
    ∃ b, c.Translates (X.left.basicOpen_le g') s b := by
  refine exists_isCommonTranslate_of_frame (f := f.left.base) (X.left.basicOpen_le g')
    (le_refl c.source) (Y.left.basicOpen_le g) hgD (operators_toRing X (X.left.basicOpen g'))
    (differentialFrameBasicOpen X c.isAffineOpen_source g' c.sourceCoord)
    (operators_toSemiring Y (Y.left.basicOpen g)) (mulOn Y (Y.left.basicOpen g))
    ((restrictSections X (X.left.basicOpen_le g')).toRingHom.comp
      (preimageSections f c.target).toRingHom)
    (restrictSections Y (Y.left.basicOpen_le g)).toRingHom
    (fun x => mulOn X c.source (preimageSections f c.target x)) (fun x => mulOn Y c.target x)
    (fun x => ?_) (fun x => restrictOperators_mulOn (Y.left.basicOpen_le g) x)
    c.translates_mulOn (isUnit_restrict_self c.isAffineOpen_target g)
    (hg ▸ isUnit_restrict_self c.isAffineOpen_source g') (fun x => ?_) (fun i => ?_) s
  · exact (restrictOperators_mulOn (X.left.basicOpen_le g') _).trans
      (coe_differentialFrameOn_coeff X (c.isAffineOpen_source.basicOpen g')
        (basicOpenCoordinates X c.isAffineOpen_source g' c.sourceCoord) _).symm
  · subst hg
    let := restrictionAlgebra X (X.left.basicOpen_le (preimageSections f c.target g))
    have : IsLocalization.Away (preimageSections f c.target g)
        Γ(X.left, X.left.basicOpen (preimageSections f c.target g)) :=
      c.isAffineOpen_source.isLocalization_basicOpen _
    obtain ⟨⟨a, _, n, rfl⟩, ha⟩ :=
      IsLocalization.surj (Submonoid.powers (preimageSections f c.target g)) x
    obtain ⟨a₀, rfl⟩ := c.surjective_preimage a
    exact ⟨a₀, n, (congrArg (fun t => x * restrictSections X _ t) (map_pow _ g n)).trans ha⟩
  · exact ⟨_, restrictOperators_op X c.isAffineOpen_source g' c.sourceCoord i ▸
      (c.translates_op i).res (X.left.basicOpen_le g')⟩

/-- **Every operator of `X` has a common translate near each point of the chart.** -/
theorem exists_isCommonTranslate {W : X.left.Opens} (hW : W ≤ c.source)
    (s : (differentialOperatorSheaf X).obj.obj (op W)) {y : X.left} (hy : y ∈ W) :
    ∃ (W' : X.left.Opens) (h : W' ≤ W), y ∈ W' ∧
      ∃ b, c.Translates (h.trans hW) (resRing (differentialOperatorSheaf X) h s) b := by
  obtain ⟨g, hyg, -, hgW⟩ := c.exists_basicOpen_preimage_le (V := ⊤) (hW hy) hy trivial
  have hpre : X.left.basicOpen (preimageSections f c.target g) = f.left ⁻¹ᵁ Y.left.basicOpen g :=
    (congrArg X.left.basicOpen (preimageSections_apply f c.target g)).trans
      (Scheme.preimage_basicOpen f.left g).symm
  exact ⟨X.left.basicOpen (preimageSections f c.target g), hpre.le.trans hgW, hpre.ge hyg,
    c.exists_translates_basicOpen rfl hpre.le _⟩

end ImmersionChart

end ClassicalLanglands.SixOperations

end
