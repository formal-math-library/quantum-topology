import Canon.Lemmas.ClassicalLanglands.DModule.FunctionsCyclic
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamChart

/-!
# The functions as a quotient of the operators, as sheaves

On an affine scheme with coordinates the sheaf `D / ∑ D ∂_i` of all coordinate derivations is the
structure module, by `1`.

## Main results

* `ClassicalLanglands.SixOperations.SheafRightQuotient.exists_iso_quot`: a module that a global
  section presents locally by its relations is the quotient by these relations.
* `ClassicalLanglands.SixOperations.FunctionsQuotient.quotStructureIso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations

open ClassicalLanglands.SixOperations.RightQuotient in
/-- A module generated freely over the functions by an element killed by the derivations of a frame
is the operators modulo these. -/
theorem bijective_of_differentialFrame {A N : Type*} {D : Type u} [CommRing A] [Ring D]
    [AddCommGroup N] [Module D N] {n : ℕ} (Φ : DifferentialFrame A D n) {z : N}
        (hz : ∀ i, Φ.op i • z = 0)
    (hbij : Function.Bijective fun a : A => Φ.coeff a • z) {b : Fin n → D} (hb : b = Φ.op)
    {f : (D ⧸ leftIdeal b n) →ₗ[D] N} (hf : ∀ r, f (Submodule.Quotient.mk r) = r • z) :
    Function.Bijective f := by
  subst hb
  refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h : r ∈ LinearMap.ker (LinearMap.toSpanSingleton D N z) := (hf r).symm.trans hx
    rw [Φ.ker_toSpanSingleton hz hbij.1] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨l, rfl⟩
    exact ⟨l, l.2, rfl⟩
  · obtain ⟨a, ha⟩ := hbij.2 y
    exact ⟨_, (hf _).trans ha⟩

end ClassicalLanglands.SixOperations

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open ClassicalLanglands.SixOperations.RightQuotient

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {d : ℕ}
  {a : Fin d → R.obj.obj (op (⊤ : Opens X))} {M : SheafOfModules.{u} R} {m : M.val.obj (op ⊤)}
  (hm : ∀ l, a l • m = 0)

include hm in
theorem resElts_smul_eq_zero {V : Opens X} (h : V ≤ ⊤) (l : Fin d) :
    resElts R a h l • (M.val.map (homOfLE h).op).hom m = 0 :=
  (M.val.map_smul (homOfLE h).op (a l) m).symm.trans
    ((congrArg (M.val.map (homOfLE h).op) (hm l)).trans (map_zero _))

/-- Operators modulo the relations applied to a global section. -/
def applySection (V : Opens X) :
    (R.obj.obj (op V) ⧸ leftIdeal (resElts R a (le_top : V ≤ ⊤)) d) →ₗ[R.obj.obj (op V)]
      M.val.obj (op V) :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton _ _
      ((M.val.map (homOfLE (le_top : V ≤ ⊤)).op).hom m))
    (Submodule.span_le.2 fun _ ⟨l, _, hl⟩ => hl ▸ resElts_smul_eq_zero hm le_top l)

theorem applySection_res {V W : Opens X} (h : W ≤ V)
    (x : R.obj.obj (op V) ⧸ leftIdeal (resElts R a (le_top : V ≤ ⊤)) d) :
    applySection hm W (quotRes R a d le_top h x) =
      M.val.map (homOfLE h).op (applySection hm V x) := by
  refine Submodule.Quotient.induction_on _ x fun r => ?_
  refine Eq.trans ?_ (M.val.map_smul (homOfLE h).op r _).symm
  refine congrArg (fun z : M.val.obj (op W) => resRing R h r • z) ?_
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_comp (homOfLE (le_top : V ≤ ⊤)).op
    (homOfLE h).op) m

/-- Sections over an open set that a frame of operators generates freely over the functions. -/
private theorem bijective_applySection_of_frame {A : Type*} [CommRing A] {V : Opens X}
    (Φ : DifferentialFrame A (R.obj.obj (op V)) d) (hΦ : resElts R a (le_top : V ≤ ⊤) = Φ.op)
    {z : M.val.obj (op V)} (hz : (M.val.map (homOfLE (le_top : V ≤ ⊤)).op).hom m = z)
    {e : A → M.val.obj (op V)} (he : Function.Bijective e) (h : ∀ b, Φ.coeff b • z = e b) :
    Function.Bijective (applySection hm V) :=
  bijective_of_differentialFrame Φ (fun l => hΦ ▸ hz ▸ resElts_smul_eq_zero hm le_top l)
    (funext h ▸ he) hΦ fun r => congrArg (fun z : M.val.obj (op V) => r • z) hz

/-- The map of presheaves given by a global section. -/
def pieceToModule : piece R a d ⟶ M.val :=
  PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom ((applySection hm V.unop).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom _ (⟨le_top⟩ : PLift (V.unop ≤ (⊤ : Opens X)))))
      naturality := fun V W i => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun f =>
        (congrArg (applySection hm W.unop)
          (pieceRes_apply R a d i.unop.le (le_top : V.unop ≤ ⊤) f ⟨le_top⟩)).trans
          (applySection_res hm i.unop.le (f ⟨le_top⟩)) }
    fun V r f => (applySection hm V.unop).map_smul r (f ⟨le_top⟩)

/-- A locally bijective map of a presheaf of modules to a sheaf makes the sheaf its
sheafification. -/
theorem exists_iso_of_locally_bijective {P : PresheafOfModules.{u} R.obj} (φ : P ⟶ M.val)
    (hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map φ))
    (hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map φ)) :
    ∃ e : (PresheafOfModules.sheafification.{u} (𝟙 R.obj)).obj P ≅ M,
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M e.hom = φ := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  let φ' : P ⟶ (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M := φ
  have hW : (Opens.grothendieckTopology X).W (A := AddCommGrpCat.{u})
      ((PresheafOfModules.toPresheaf _).map φ) :=
    GrothendieckTopology.W_of_isLocallyBijective _ _
  have h₁ : IsIso ((PresheafOfModules.sheafification (𝟙 R.obj)).map φ') := by
    have := (GrothendieckTopology.W_iff _ _).1 hW
    have : IsIso ((SheafOfModules.toSheaf.{u} R).map
        ((PresheafOfModules.sheafification (𝟙 R.obj)).map φ')) := this
    exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf.{u} R)
  have := adj.counit_isIso_of_R_fully_faithful
  have h₂ : IsIso ((PresheafOfModules.sheafification (𝟙 R.obj)).map φ' ≫ adj.counit.app M) :=
    IsIso.comp_isIso' h₁ (NatIso.isIso_app_of_isIso _ _)
  exact ⟨@asIso _ _ _ _ _ h₂, by
    change adj.homEquiv P M ((PresheafOfModules.sheafification _).map φ' ≫ adj.counit.app M) = φ'
    rw [← Adjunction.homEquiv_counit, Equiv.apply_symm_apply]⟩

theorem isLocallyInjective_pieceToModule
    (hbij : ∀ (V : Opens X), ∀ x ∈ V, ∃ W ≤ V, x ∈ W ∧ Function.Bijective (applySection hm W)) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map (pieceToModule hm)) where
  equalizerSieve_mem {V} f f' h x hx := by
    obtain ⟨W, hWV, hxW, hW⟩ := hbij V.unop x hx
    refine ⟨W, homOfLE hWV, funext fun p => hW.1 ?_, hxW⟩
    have key : ∀ f : Piece R a d V.unop, applySection hm W (pieceRes R a d hWV f p) =
        (M.val.map (homOfLE hWV).op).hom (applySection hm V.unop (f ⟨le_top⟩)) := fun f =>
      (congrArg (applySection hm W) (pieceRes_apply R a d hWV (le_top : V.unop ≤ ⊤) f p)).trans
        (applySection_res hm hWV (f ⟨le_top⟩))
    exact (key f).trans ((congrArg (M.val.map (homOfLE hWV).op).hom h).trans (key f').symm)

theorem isLocallySurjective_pieceToModule
    (hbij : ∀ (V : Opens X), ∀ x ∈ V, ∃ W ≤ V, x ∈ W ∧ Function.Bijective (applySection hm W)) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map (pieceToModule hm)) where
  imageSieve_mem {V} s x hx := by
    obtain ⟨W, hWV, hxW, hW⟩ := hbij V x hx
    obtain ⟨q, hq⟩ := hW.2 ((M.val.map (homOfLE hWV).op).hom s)
    exact ⟨W, homOfLE hWV, ⟨fun _ => q, hq⟩, hxW⟩

omit hm in
/-- The value at one of a map out of a quotient. -/
theorem sectionsEquiv_fromZero (hc : ∀ i i', Commute (a i) (a i'))
    (hreg : IsLocallyRightRegular R a) (j : ℕ) (φ : quot R a j ⟶ M) :
    sectionsEquiv R a M ((ClassicalLanglands.SixOperations.SheafRightQuotient.tower R hc
        hreg).fromZero j ≫ φ) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M φ).app
        (op ⊤)).hom (fun _ => Submodule.Quotient.mk 1 : Piece R a j ⊤) := by
  induction j with
  | zero =>
    refine (congrArg (sectionsEquiv R a M) (Category.id_comp φ)).trans ?_
    exact sectionsEquiv_apply R a φ
  | succ j ih =>
    refine (congrArg (sectionsEquiv R a M) (Category.assoc _ _ φ)).trans ((ih _).trans ?_)
    have h : (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M
        ((PresheafOfModules.sheafification (𝟙 R.obj)).map (pieceProj R a j) ≫ φ) =
        pieceProj R a j ≫
          (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M φ :=
      Adjunction.homEquiv_naturality_left _ _ _
    exact congrArg (fun g : piece R a j ⟶ _ => (g.app (op ⊤)).hom
      (fun _ => Submodule.Quotient.mk 1 : Piece R a j ⊤)) h

/-- **A module that a global section presents locally by its relations** is the quotient by these
relations, and maps out of it are determined by the value at the section. -/
theorem exists_iso_quot (hc : ∀ i i', Commute (a i) (a i')) (hreg : IsLocallyRightRegular R a)
    (hbij : ∀ (V : Opens X), ∀ x ∈ V, ∃ W ≤ V, x ∈ W ∧ Function.Bijective (applySection hm W)) :
    Nonempty (quot R a d ≅ M) ∧ ∀ N : SheafOfModules.{u} R,
      Function.Injective fun f : M ⟶ N => (f.val.app (op ⊤)).hom m := by
  obtain ⟨e, he⟩ := exists_iso_of_locally_bijective (pieceToModule hm)
    (isLocallyInjective_pieceToModule hm hbij) (isLocallySurjective_pieceToModule hm hbij)
  have h : sectionsEquiv R a M ((ClassicalLanglands.SixOperations.SheafRightQuotient.tower R hc
      hreg).fromZero d ≫ e.hom) = m := by
    refine (sectionsEquiv_fromZero hc hreg d e.hom).trans ?_
    rw [he]
    exact (one_smul (R.obj.obj (op ⊤)) _).trans
      (ConcreteCategory.congr_hom (M.val.presheaf.map_id (op ⊤)) m)
  have key : ∀ (N : SheafOfModules.{u} R) (f : M ⟶ N),
      quotSection R hc hreg N (e.hom ≫ f) = (f.val.app (op ⊤)).hom m := fun N f =>
    ((congrArg (sectionsEquiv R a N)
      (Category.assoc ((ClassicalLanglands.SixOperations.SheafRightQuotient.tower R hc
          hreg).fromZero d) e.hom f).symm).trans
        (sectionsEquiv_comp R a _ f)).trans (congrArg (f.val.app (op ⊤)).hom h)
  exact ⟨⟨e⟩, fun N f g hfg => (cancel_epi e.hom).1 (injective_quotSection R hc hreg N
    ((key N f).trans (hfg.trans (key N g).symm)))⟩

end ClassicalLanglands.SixOperations.SheafRightQuotient

namespace ClassicalLanglands.SixOperations.FunctionsQuotient

open ClassicalLanglands.SixOperations.RightQuotient SheafRightQuotient
  ClassicalLanglands.SixOperations.SheafRightQuotient
  ClassicalLanglands.SixOperations.RelativeDeRham

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (hU : IsAffineOpen (⊤ : X.left.Opens)) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n))

/-- The function `1` on an open, as a section of the structure module. -/
abbrev one (V : X.left.Opens) : (structureModule X).val.obj (op V) := (1 : Γ(X.left, V))

omit [CharZero k] in
theorem map_one_section {V W : X.left.Opens} (h : W ≤ V) :
    (structureModule X).val.map (homOfLE h).op (one V) = one W :=
  map_one (restrictSections X h)

theorem chartOps_smul_one (l : Fin n) : chartOps X hU c id l • one (⊤ : X.left.Opens) = 0 :=
  (differentialFrameOn_op_apply X hU c l 1).trans (c.deriv l).map_one_eq_zero

theorem bijective_applySection_basicOpen (g : Γ(X.left, ⊤)) :
    Function.Bijective (applySection (chartOps_smul_one hU c) (X.left.basicOpen g)) :=
  bijective_applySection_of_frame (R := differentialOperatorSheaf X) (M := structureModule X)
    (chartOps_smul_one hU c) (V := X.left.basicOpen g) (differentialFrameBasicOpen X hU g c)
    (funext fun l => restrictOperators_op X hU g c l) (z := one (X.left.basicOpen g))
    (map_one_section le_top) Function.bijective_id fun a =>
      (congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen g)) =>
        P • one (X.left.basicOpen g)) (coe_differentialFrameOn_coeff X _ _ a)).trans
          ((mul_one (restrictSections X le_rfl a)).trans (restrictSections_self ..))

/-- **The functions are the operators modulo the derivations**, by `1`. -/
theorem nonempty_quotStructureIso :
    Nonempty (quot (differentialOperatorSheaf X) (chartOps X hU c id) n ≅ structureModule X) ∧
      ∀ N : SheafOfModules.{u} (differentialOperatorSheaf X), Function.Injective
        fun f : structureModule X ⟶ N => (f.val.app (op ⊤)).hom (one ⊤) :=
  exists_iso_quot (chartOps_smul_one hU c) (commute_chartOps X hU c id)
    (isLocallyRightRegular_op X hU c id Function.injective_id) fun V x hx => by
      obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ trivial
      exact ⟨X.left.basicOpen g, hg, hxg, bijective_applySection_basicOpen hU c g⟩

/-- **The functions are the operators modulo the derivations.** -/
def quotStructureIso : quot (differentialOperatorSheaf X) (chartOps X hU c id) n ≅
    structureModule X :=
  (nonempty_quotStructureIso hU c).1.some

end ClassicalLanglands.SixOperations.FunctionsQuotient

end
