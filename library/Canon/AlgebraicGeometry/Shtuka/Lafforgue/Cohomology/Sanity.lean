import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Cohomology
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.Tactic.FinCases

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry.Chtouca

noncomputable section

namespace ChtoucaCohomologySanity

/-- An object of the model over `X`, a degree `ofAdd d` and a trace function. -/
abbrev Model (X : Type) : Type := Multiplicative ℤ × (X → ℚ)

/-- `f^*` in the model, `(d, φ) ↦ (d, φ ∘ f)`, as a monoid map. -/
def modelPull {X Y : Type} (f : X ⟶ Y) : Model Y →* Model X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x))

/-- The shift `[n]` of the model, `(ofAdd d, φ) ↦ (ofAdd (d − n), φ)`. -/
def modelShift (X : Type) : ShiftMkCore (Discrete (Model X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by
      simp only [neg_zero, ofAdd_zero, one_mul]) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism on `Type`. -/
def model : ShriekSheafFormalism (Type) where
  D X := Discrete (Model X)
  hasShift X := hasShiftMk _ _ (modelShift X)
  pull f := Discrete.monoidalFunctor (modelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by
      simp only [id_apply, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff,
        finsum_cond_eq_left, Prod.mk.eta, Discrete.functor_obj_eq_as, Discrete.mk_as,
        Functor.id_obj])))

/-- The model has at most one morphism between two objects. -/
instance (X : Type) (K K' : model.D X) : Subsingleton (K ⟶ K') :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

/-- A fibre sum over an injective map at a point of its image. -/
lemma finsum_fibre_eq {X Y : Type} {f : X → Y} (hf : Function.Injective f) (φ : X → ℚ)
    {a : X} {y : Y} (h : f a = y) : ∑ᶠ z ∈ {z | f z = y}, φ z = φ a := by
  subst h
  rw [show {z | f z = f a} = {a} from Set.ext fun z => ⟨fun hz => hf hz, fun hz => congrArg f hz⟩]
  exact finsum_mem_singleton

/-- A fibre sum off the image is `0`. -/
lemma finsum_fibre_eq_zero {X Y : Type} (f : X → Y) (φ : X → ℚ) {y : Y}
    (h : ∀ z, f z ≠ y) : ∑ᶠ z ∈ {z | f z = y}, φ z = 0 := by
  rw [show {z | f z = y} = (∅ : Set X) from Set.eq_empty_of_forall_notMem h]
  exact finsum_mem_empty

/-- Over a nonempty space the model has no zero object. -/
lemma not_isZero_model {X : Type} (x : X) (K : model.D X) : ¬ IsZero K := fun h ↦ by
  have e := congrFun (congrArg Prod.snd
    (Discrete.eq_of_hom (h.to_ (⟨(K.as.1, K.as.2 + 1)⟩ : Discrete (Model X))))) x
  simp only [Pi.add_apply, left_eq_add, Pi.one_apply, one_ne_zero] at e

/-- The constant sheaf `E[d]` on `Fin 2`, smooth everywhere, as an intersection complex
(perversity: every object). Degenerate: `U = univ` and the model is thin with no zero object, so
the hom clauses hold vacuously; `jShriekIC` is the non-degenerate MODEL. -/
def constantIC (d : ℤ) : IntersectionComplex model (Set.univ : Set (Fin 2)) d fun _ => True where
  obj := (⟨(Multiplicative.ofAdd (-d), fun _ => 1)⟩ : Discrete _)
  perv_obj := trivial
  restrictIso := eqToIso (Discrete.ext (Prod.ext (mul_one _).symm rfl))
  isZero_stalk _ hx := (hx (Set.mem_univ _)).elim
  isZero_of_mono _ _ _ h := (not_isZero_model PUnit.unit _ (h 0 (Set.mem_univ _))).elim
  isZero_of_epi _ _ _ h := (not_isZero_model PUnit.unit _ (h 0 (Set.mem_univ _))).elim

/-- On a space smooth everywhere of relative dimension `d`, the intersection complex is the
constant sheaf `E` in degree `−d`.
Catalogue: nt-def-intersection-complex-sheaf-on-the-quotient-chtouca-stack. -/
theorem intersectionComplex_obj_of_univ {Z : Type} (d : ℤ) (perv : ObjectProperty (model.D Z))
    (ic : IntersectionComplex model (Set.univ : Set Z) d perv) :
    ic.obj = (⟨(Multiplicative.ofAdd (-d), fun _ => 1)⟩ : Discrete _) := by
  have h := Discrete.eq_of_hom ic.restrictIso.hom
  have h1 : ic.obj.as.1 = Multiplicative.ofAdd (-d) * 1 := congrArg Prod.fst h
  have h2 : ∀ x, ic.obj.as.2 x = 1 := fun x => congrFun (congrArg Prod.snd h) ⟨x, trivial⟩
  exact Discrete.ext (Prod.ext (h1.trans (mul_one _)) (funext h2))

/-- A skyscraper at a point of a two-point space smooth everywhere is not an intersection
complex.
Catalogue: nt-def-intersection-complex-sheaf-on-the-quotient-chtouca-stack. -/
theorem intersectionComplex_ne_skyscraper (d : ℤ) (perv : ObjectProperty (model.D (Fin 2)))
    (ic : IntersectionComplex model (Set.univ : Set (Fin 2)) d perv) :
    ic.obj ≠ (⟨(Multiplicative.ofAdd (-d), fun x => if x = 0 then 1 else 0)⟩ : Discrete _) := by
  rw [intersectionComplex_obj_of_univ]
  intro h
  have := congrFun (congrArg Prod.snd (congrArg Discrete.as h)) 1
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at this

/-- The constant intersection complex on `Fin 2` is `E[d]` in degree `−d`, for every `d`.
Catalogue: nt-def-intersection-complex-sheaf-on-the-quotient-chtouca-stack. -/
theorem constantIC_obj (d : ℤ) :
    (constantIC d).obj = (⟨(Multiplicative.ofAdd (-d), fun _ => 1)⟩ : Discrete _) :=
  intersectionComplex_obj_of_univ d _ (constantIC d)

/-- For the legs `p = id` on `Fin 2` and `Cht^{≤µ} = {0}`, the cohomology sheaf of the constant
sheaf is the skyscraper `δ₀` (the points outside the truncation do not contribute).
Catalogue: nt-def-cohomology-sheaf-of-the-truncated-chtouca-stack. -/
theorem cohomologySheaf_fin_two :
    (cohomologySheaf model (id : Fin 2 → Fin 2) {0}).obj (⟨(1, fun _ => 1)⟩ : Discrete _) =
      (⟨(1, fun y => if y = 0 then 1 else 0)⟩ : Discrete _) := by
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  change ∑ᶠ z ∈ {z : ({0} : Set (Fin 2)) | z.1 = y}, (1 : ℚ) = _
  fin_cases y
  · show ∑ᶠ z ∈ {z : ({0} : Set (Fin 2)) | z.1 = 0}, (1 : ℚ) = 1
    exact finsum_fibre_eq Subtype.val_injective (fun _ => (1 : ℚ))
      (a := (⟨0, Set.mem_singleton 0⟩ : ({0} : Set (Fin 2)))) rfl
  · show ∑ᶠ z ∈ {z : ({0} : Set (Fin 2)) | z.1 = 1}, (1 : ℚ) = 0
    exact finsum_fibre_eq_zero _ _ fun z hz => absurd (hz.symm.trans z.2) (by decide)

/-- The empty truncation gives the zero sheaf (in the degree of `K`).
Catalogue: nt-def-cohomology-sheaf-of-the-truncated-chtouca-stack. -/
theorem cohomologySheaf_empty {Z B : Type} (p : Z → B) (K : model.D Z) :
    (cohomologySheaf model p ∅).obj K = (⟨(K.as.1, 0)⟩ : Discrete _) :=
  Discrete.ext (Prod.ext rfl (funext fun _ => finsum_fibre_eq_zero _ _ fun z => z.2.elim))

/-- `ε : Fin 3 → Fin 2`, `0 ↦ 0`, `1, 2 ↦ 1`. -/
def eps (z : Fin 3) : Fin 2 := if z = 0 then 0 else 1

/-- A constant Satake functor with value `δ₁` on `Gr = Fin 2`. -/
def satake : FDRep ℚ Unit ⥤ model.D (Fin 2) :=
  (Functor.const _).obj (⟨(1, fun g => if g = 1 then 1 else 0)⟩ : Discrete _)

/-- `F_W = ε^*S_W`: the pullback of `δ₁` along `ε` is the indicator of `ε⁻¹(1) = {1, 2}`, in the
degree of `S_W`.
Catalogue: nt-def-intersection-complex-of-the-chtouca-stack-functorial-in-the. -/
theorem intersectionComplexOfRep_obj (W : FDRep ℚ Unit) :
    (intersectionComplexOfRep model satake eps).obj W =
      (⟨(1, fun z => if z = 0 then 0 else 1)⟩ : Discrete _) := by
  refine Discrete.ext (Prod.ext rfl (funext fun z => ?_))
  fin_cases z <;> rfl

/-- `H^{≤µ}_{N,I,W}` on `p = id : Fin 3 → Fin 3` with `Cht^{≤µ} = {0, 1}`: only `1` lies in the
truncation and over `1 ∈ Gr`, so the cohomology sheaf is `δ₁`.
Catalogue: nt-def-w-functorial-cohomology-sheaf-of-the-chtouca-stack. -/
theorem cohomologySheafOfRep_obj (W : FDRep ℚ Unit) :
    (cohomologySheafOfRep model satake eps (id : Fin 3 → Fin 3) {z | z ≠ 2}).obj W =
      (⟨(1, fun y => if y = 1 then 1 else 0)⟩ : Discrete _) := by
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  change ∑ᶠ z ∈ {z : ({z | z ≠ 2} : Set (Fin 3)) | z.1 = y},
    (if eps z.1 = 1 then (1 : ℚ) else 0) = _
  fin_cases y
  · show ∑ᶠ z ∈ {z : ({z | z ≠ 2} : Set (Fin 3)) | z.1 = 0},
      (if eps z.1 = 1 then (1 : ℚ) else 0) = 0
    rw [finsum_fibre_eq Subtype.val_injective
      (fun z : ({z | z ≠ 2} : Set (Fin 3)) => if eps z.1 = 1 then (1 : ℚ) else 0)
      (a := ⟨0, by decide⟩) rfl]
    simp only [eps, Fin.isValue, ↓reduceIte, zero_ne_one]
  · show ∑ᶠ z ∈ {z : ({z | z ≠ 2} : Set (Fin 3)) | z.1 = 1},
      (if eps z.1 = 1 then (1 : ℚ) else 0) = 1
    rw [finsum_fibre_eq Subtype.val_injective
      (fun z : ({z | z ≠ 2} : Set (Fin 3)) => if eps z.1 = 1 then (1 : ℚ) else 0)
      (a := ⟨1, by decide⟩) rfl]
    simp only [eps, Fin.isValue, one_ne_zero, ↓reduceIte]
  · show ∑ᶠ z ∈ {z : ({z | z ≠ 2} : Set (Fin 3)) | z.1 = 2},
      (if eps z.1 = 1 then (1 : ℚ) else 0) = 0
    exact finsum_fibre_eq_zero _ _ fun z hz => z.2 hz

/-- The empty truncation gives the zero sheaf for every `W`.
Catalogue: nt-def-w-functorial-cohomology-sheaf-of-the-chtouca-stack. -/
theorem cohomologySheafOfRep_empty {Z B Gr : Type} (S : FDRep ℚ Unit ⥤ model.D Gr) (ε : Z → Gr)
    (p : Z → B) (W : FDRep ℚ Unit) :
    (cohomologySheafOfRep model S ε p ∅).obj W = (⟨((S.obj W).as.1, 0)⟩ : Discrete _) :=
  Discrete.ext (Prod.ext rfl (funext fun _ => finsum_fibre_eq_zero _ _ fun z => z.2.elim))

/-- If no `V_ω` maps nontrivially to `W` (every `W_ω = 0`), then `Cht_{N,I,W}` is empty.
Catalogue: nt-not-isotypic-decomposition-of-a-representation-of-i-and-the-chto. -/
theorem locusOfRep_eq_empty {E G Λ Z : Type} [Field E] [Group G] (cht : Λ → Set Z)
    (V : Λ → FDRep E G) (W : FDRep E G) (h : ∀ ω, Subsingleton (V ω ⟶ W)) :
    locusOfRep cht V W = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  simp only [locusOfRep, Set.mem_iUnion] at hz
  obtain ⟨ω, hω, -⟩ := hz
  exact not_nontrivial_iff_subsingleton.mpr (h ω) hω

/-- For `V_ω ≠ 0`, `ω` is in the isotypic support of `V_ω` and `Cht_ω ⊆ Cht_{V_ω}`.
Catalogue: nt-not-isotypic-decomposition-of-a-representation-of-i-and-the-chto. -/
theorem subset_locusOfRep_self {E G Λ Z : Type} [Field E] [Group G] (cht : Λ → Set Z)
    (V : Λ → FDRep E G) (ω : Λ) (h : 𝟙 (V ω) ≠ 0) : cht ω ⊆ locusOfRep cht V (V ω) :=
  fun _ hz => Set.mem_biUnion (x := ω) (show Nontrivial (V ω ⟶ V ω) from ⟨⟨𝟙 _, 0, h⟩⟩) hz

/-- `F_J` is an isomorphism when the extension map is (the base change map and the comparison
`F^{I₁} : Fr^*K₁ ≅ K₂` are isomorphisms), for any two spaces and `Fr` over `Frob_J`.
Catalogue: nt-con-action-of-partial-frobenius-morphisms-on-cohomology-sheaves. -/
theorem isIso_partialFrobeniusAction (F : ShriekSheafFormalism.{0} (Type))
    {Z₁ Z₂ B : Type} (p₁ : Z₁ → B) (p₂ : Z₂ → B) (fr : Z₂ → Z₁) (frobJ : B → B)
    (hfr : ∀ z, p₁ (fr z) = frobJ (p₂ z)) (trunc : Set Z₁) (trunc' : Set Z₂)
    (htr : fr ⁻¹' trunc ⊆ trunc') (K₁ : F.D Z₁) (K₂ : F.D Z₂)
    (φ : (F.pull (TypeCat.ofHom fr)).obj K₁ ≅ K₂)
    (bc : (F.pull (TypeCat.ofHom frobJ)).obj ((cohomologySheaf F p₁ trunc).obj K₁) ≅
      (F.pushShriek (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) => p₂ z)).obj
        ((F.pull (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) => (⟨fr z, z.2⟩ : trunc))).obj
          ((F.pull (TypeCat.ofHom (Subtype.val : trunc → Z₁))).obj K₁)))
    (ext : (F.pushShriek (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) => p₂ z)).obj
        ((F.pull (TypeCat.ofHom (Set.inclusion htr))).obj
          ((F.pull (TypeCat.ofHom (Subtype.val : trunc' → Z₂))).obj K₂)) ⟶
      (cohomologySheaf F p₂ trunc').obj K₂) [IsIso ext] :
    IsIso (partialFrobeniusAction F p₁ p₂ fr frobJ hfr trunc trunc' htr K₁ K₂ φ bc ext) := by
  unfold partialFrobeniusAction
  refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ?_ inferInstance)
  exact ((F.pushShriek (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) => p₂ z)).mapIso
    ((F.pullComp (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) => (⟨fr z, z.2⟩ : trunc))
      (TypeCat.ofHom (Subtype.val : trunc → Z₁))).symm.app K₁ ≪≫
    (F.pullComp (TypeCat.ofHom (Subtype.val : ↥(fr ⁻¹' trunc) → Z₂)) (TypeCat.ofHom fr)).app K₁ ≪≫
    (F.pull (TypeCat.ofHom (Subtype.val : ↥(fr ⁻¹' trunc) → Z₂))).mapIso φ ≪≫
    (F.pullComp (TypeCat.ofHom (Set.inclusion htr))
      (TypeCat.ofHom (Subtype.val : trunc' → Z₂))).app K₂)).isIso_hom

/-- `ℤ`-modules, as a category with morphisms in `Type 1`, with `⊗_ℤ`. -/
abbrev ModLift : Type 1 :=
  Monoidal.Transported (ULiftHom.equiv : ModuleCat.{0} ℤ ≌ ULiftHom.{1} (ModuleCat.{0} ℤ))

/-- The underlying `ℤ`-module of an object of `ModLift`. -/
def car (M : ModLift) : ModuleCat.{0} ℤ := ULiftHom.objDown M

/-- A `ℤ`-module as an object of `ModLift`. -/
abbrev modOf (A : Type) [AddCommGroup A] [Module ℤ A] : ModLift := ULiftHom.objUp (ModuleCat.of ℤ A)

/-- A linear map as a morphism of `ModLift`. -/
def modHom {M N : ModLift} (f : car M →ₗ[ℤ] car N) : M ⟶ N :=
  ⟨ModuleCat.ofHom (X := car M) (Y := car N) f⟩

/-- A linear equivalence as an isomorphism of `ModLift`. -/
def modIso {M N : ModLift} (e : car M ≃ₗ[ℤ] car N) : M ≅ N where
  hom := modHom e.toLinearMap
  inv := modHom e.symm.toLinearMap
  hom_inv_id := ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ e.symm_apply_apply x))
  inv_hom_id := ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ e.apply_symm_apply x))

/-- The trivial shift `[n] = 𝟭` on `X → ModLift`. -/
def modShift (X : Type) : ShiftMkCore (X → ModLift) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _
  assoc_hom_app _ _ _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, Functor.id_map,
      Category.comp_id, eqToHom_refl]
  zero_add_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, eqToHom_refl,
      Iso.refl_inv, Functor.id_map, Category.comp_id]
  add_zero_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app, eqToHom_refl,
      Iso.refl_inv, Category.comp_id]

/-- `f^*` in the module model, `K ↦ K ∘ f`. -/
def modPull {X Y : Type} (f : X ⟶ Y) : (Y → ModLift) ⥤ (X → ModLift) :=
  Functor.pi' fun x ↦ Pi.eval (fun _ : Y ↦ ModLift) (f x)

/-- `f^*` is monoidal for the pointwise `⊗`. -/
instance {X Y : Type} (f : X ⟶ Y) : (modPull f).Monoidal :=
  inferInstanceAs (Functor.pi' fun x ↦ Pi.eval (fun _ : Y ↦ ModLift) (f x)).Monoidal

/-- `f_!` in the module model, `(f_! K)_y = ∏_{f x = y} K_x`. -/
def modPush {X Y : Type} (f : X ⟶ Y) : (X → ModLift) ⥤ (Y → ModLift) where
  obj K y := ULiftHom.objUp
    (@ModuleCat.of ℤ _ (∀ x : {x // f x = y}, car (K x)) _ (Pi.module _ _ _))
  map φ y := modHom (LinearMap.pi fun x : {x // f x = y} ↦ (φ x.1).down.hom ∘ₗ LinearMap.proj x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibre of `𝟙` over `y` is the point `y`. -/
@[instance_reducible] def uniqueFibre {X : Type} (y : X) : Unique {x // (𝟙 X : X ⟶ X) x = y} where
  default := ⟨y, rfl⟩
  uniq := fun ⟨_, hx⟩ ↦ Subtype.ext hx

/-- `𝟙_! ≅ 𝟭` in the module model, `∏_{x = y} K_x = K_y`. -/
def modPushId (X : Type) : modPush (𝟙 X) ≅ 𝟭 (X → ModLift) :=
  NatIso.ofComponents (fun K ↦ Pi.isoMk fun y ↦
    letI := uniqueFibre y
    modIso (LinearEquiv.piUnique ℤ fun x : {x // (𝟙 X : X ⟶ X) x = y} ↦ car (K x)))
    fun _ ↦ rfl

/-- `𝟙^* ≅ 𝟭` in the module model, the sign `−1` on every stalk. -/
def modPullId (X : Type) : modPull (𝟙 X) ≅ 𝟭 (X → ModLift) :=
  NatIso.ofComponents (fun K ↦ Pi.isoMk fun x ↦ modIso (LinearEquiv.neg ℤ)) fun φ ↦ by
    funext x
    refine ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_))
    change -((φ x).down.hom v) = (φ x).down.hom (-v)
    exact (map_neg (φ x).down.hom v).symm

/-- The module model. -/
def modModel : ShriekSheafFormalism.{1} (Type) where
  D X := X → ModLift
  hasShift X := hasShiftMk _ _ (modShift X)
  pull f := modPull f
  pushShriek f := modPush f
  pullId X := modPullId X
  pullComp _ _ := Iso.refl _
  pushShriekId X := modPushId X

/-- The zero module. -/
abbrev zeroM : ModLift := modOf PUnit

example : (𝟙_ ModLift) = modOf ℤ := rfl

/-- An object of `D(I)` whose stalks are all zero is a zero object. -/
lemma isZero_of_subsingleton {I : Type} (M : I → ModLift) (h : ∀ i, Subsingleton (car (M i))) :
    IsZero M where
  unique_to N := ⟨{ default := fun i ↦ modHom 0
                    uniq := fun f ↦ funext fun i ↦ ULift.ext _ _ (ModuleCat.hom_ext
                      (LinearMap.ext fun v ↦ by
                        rw [(h i).elim v 0]
                        exact (map_zero _).trans (map_zero _).symm)) }⟩
  unique_from N := ⟨{ default := fun i ↦ modHom 0
                      uniq := fun f ↦ funext fun i ↦ ULift.ext _ _ (ModuleCat.hom_ext
                        (LinearMap.ext fun _ ↦ (h i).elim _ _)) }⟩

/-- `ℚ` as an object of `ModLift`. -/
abbrev ratM : ModLift := modOf ℚ

/-- The zero morphism of `ModLift`. -/
def modZero (M N : ModLift) : M ⟶ N := modHom 0

/-- `U = {0} ⊂ Fin 2`. -/
abbrev U0 : Set (Fin 2) := {0}

/-- Two morphisms of `ModLift` out of a module with at most one element agree. -/
lemma modHom_ext_of_src {M N : ModLift} (h : Subsingleton (car M)) (f g : M ⟶ N) : f = g :=
  ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun v ↦ by
    rw [h.elim v 0]
    exact (map_zero _).trans (map_zero _).symm))

/-- Two morphisms of `ModLift` into a module with at most one element agree. -/
lemma modHom_ext_of_tgt {M N : ModLift} (h : Subsingleton (car N)) (f g : M ⟶ N) : f = g :=
  ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ h.elim _ _))

/-- The stalk at `x` of an object of the module model is zero when its module is. -/
lemma isZero_pointStalk {X : Type} {M : modModel.D X} {x : X} (h : Subsingleton (car (M x))) :
    IsZero ((modModel.pull (TypeCat.ofHom fun _ : PUnit.{1} ↦ x)).obj M) :=
  isZero_of_subsingleton _ fun _ ↦ h

/-- A zero object of the module model has zero stalks. -/
lemma subsingleton_of_isZero_obj {I : Type} {Y : modModel.D I} (h : IsZero Y) (i : I) :
    Subsingleton (car (Y i)) := by
  have e := h.eq_of_src (𝟙 Y) fun _ ↦ modZero _ _
  exact ⟨fun a b ↦ (congrArg (fun f : Y ⟶ Y ↦ (f i).down.hom a) e).trans
    (congrArg (fun f : Y ⟶ Y ↦ (f i).down.hom b) e).symm⟩

/-- A zero object of a full subcategory of the module model has zero stalks. -/
lemma subsingleton_of_isZero {I : Type} {P : ObjectProperty (modModel.D I)}
    {A : P.FullSubcategory} (h : IsZero A) (i : I) : Subsingleton (car (A.obj i)) := by
  have e := h.eq_of_src (𝟙 A) (ObjectProperty.homMk fun _ ↦ modZero _ _)
  exact ⟨fun a b ↦ (congrArg (fun f : A ⟶ A ↦ (f.hom i).down.hom a) e).trans
    (congrArg (fun f : A ⟶ A ↦ (f.hom i).down.hom b) e).symm⟩

/-- An object of a full subcategory of the module model with zero stalks is zero. -/
lemma isZero_of_subsingleton' {I : Type} {P : ObjectProperty (modModel.D I)}
    (A : P.FullSubcategory) (h : ∀ i, Subsingleton (car (A.obj i))) : IsZero A :=
  IsZero.of_full_of_faithful_of_isZero P.ι A (isZero_of_subsingleton A.obj h)

/-- A morphism of `D(Fin 2)` whose source has zero stalk at `0` and which is left
cancellable at `1` is a mono. -/
lemma mono_homMk_fin_two {P : ObjectProperty (modModel.D (Fin 2))} {A B : P.FullSubcategory}
    (f : A.obj ⟶ B.obj) (h0 : Subsingleton (car (A.obj 0)))
    (h1 : ∀ {N : ModLift} (g k : N ⟶ A.obj 1), g ≫ f 1 = k ≫ f 1 → g = k) :
    Mono (ObjectProperty.homMk f : A ⟶ B) :=
  ⟨fun g k e ↦ InducedCategory.hom_ext (funext fun i ↦ by
    fin_cases i
    · exact modHom_ext_of_tgt h0 _ _
    · exact h1 _ _ (congrFun (congrArg InducedCategory.Hom.hom e) 1))⟩

/-- In a full subcategory of `D(Fin 2)`, an object with zero stalk at `0` admitting a mono
into an object with zero stalk at `1` is zero. -/
lemma isZero_of_mono_fin_two {P : ObjectProperty (modModel.D (Fin 2))} {A B : P.FullSubcategory}
    (f : A ⟶ B) [Mono f] (h0 : Subsingleton (car (A.obj 0)))
    (h1 : Subsingleton (car (B.obj 1))) : IsZero A := by
  have e : 𝟙 A = ObjectProperty.homMk fun _ ↦ modZero _ _ := (cancel_mono f).1 <|
    InducedCategory.hom_ext <| funext fun i ↦ by
      fin_cases i
      · exact modHom_ext_of_src h0 _ _
      · exact modHom_ext_of_tgt h1 _ _
  refine isZero_of_subsingleton' A fun i ↦ ⟨fun a b ↦ ?_⟩
  exact (congrArg (fun f : A ⟶ A ↦ (f.hom i).down.hom a) e).trans
    (congrArg (fun f : A ⟶ A ↦ (f.hom i).down.hom b) e).symm

/-- In a full subcategory of `D(Fin 2)`, an object with zero stalk at `0` receiving an
epi from an object with zero stalk at `1` is zero. -/
lemma isZero_of_epi_fin_two {P : ObjectProperty (modModel.D (Fin 2))} {A B : P.FullSubcategory}
    (f : B ⟶ A) [Epi f] (h0 : Subsingleton (car (A.obj 0)))
    (h1 : Subsingleton (car (B.obj 1))) : IsZero A := by
  have e : 𝟙 A = ObjectProperty.homMk fun _ ↦ modZero _ _ := (cancel_epi f).1 <|
    InducedCategory.hom_ext <| funext fun i ↦ by
      fin_cases i
      · exact modHom_ext_of_tgt h0 _ _
      · exact modHom_ext_of_src h1 _ _
  refine isZero_of_subsingleton' A fun i ↦ ⟨fun a b ↦ ?_⟩
  exact (congrArg (fun f : A ⟶ A ↦ (f.hom i).down.hom a) e).trans
    (congrArg (fun f : A ⟶ A ↦ (f.hom i).down.hom b) e).symm

/-- `j_!E` on `Fin 2` for `U = {0}`: `E = ℤ` at `0` and `0` at `1`. -/
def jShriek : modModel.D (Fin 2) := ![𝟙_ ModLift, zeroM]

/-- The intersection complex of `Fin 2` relative to the smooth open `U = {0} ⊊ Fin 2` (every
object perverse, coefficients `E = ℤ`) is the extension by zero `j_!E[d]`. -/
def jShriekIC (d : ℤ) : IntersectionComplex modModel U0 d fun _ ↦ True where
  obj := jShriek
  perv_obj := trivial
  restrictIso := Pi.isoMk fun ⟨_, hu⟩ ↦ eqToIso (by subst hu; rfl)
  isZero_stalk _ hx := (hx (Set.mem_univ _)).elim
  isZero_of_mono A f _ hA := isZero_of_mono_fin_two f
    (subsingleton_of_isZero_obj (hA 0 rfl) PUnit.unit) (inferInstanceAs (Subsingleton PUnit))
  isZero_of_epi A f _ hA := isZero_of_epi_fin_two f
    (subsingleton_of_isZero_obj (hA 0 rfl) PUnit.unit) (inferInstanceAs (Subsingleton PUnit))

/-- An intersection complex of `Fin 2` relative to `U = {0}` (every object perverse) has zero
stalk off `U`: a nonzero stalk at `1` would be a perverse subobject supported on `Z ∖ U`.
Catalogue: nt-def-intersection-complex-sheaf-on-the-quotient-chtouca-stack. -/
theorem intersectionComplex_stalk_eq_zero (d : ℤ)
    (ic : IntersectionComplex modModel U0 d fun _ ↦ True) (v : car (ic.obj 1)) : v = 0 := by
  let M : modModel.D (Fin 2) := ![zeroM, ic.obj 1]
  let F : M ⟶ ic.obj := fun i ↦ Fin.cases (motive := fun i ↦ M i ⟶ ic.obj i) (modZero _ _)
    (fun j ↦ Fin.cases (motive := fun j ↦ M j.succ ⟶ ic.obj j.succ) (𝟙 _) (fun k ↦ k.elim0) j) i
  have := mono_homMk_fin_two (P := fun _ ↦ True) (A := ⟨M, trivial⟩)
    (B := ⟨ic.obj, ic.perv_obj⟩) F
    (inferInstanceAs (Subsingleton PUnit)) fun g k e ↦
      (Category.comp_id g).symm.trans (e.trans (Category.comp_id k))
  have hz := ic.isZero_of_mono ⟨M, trivial⟩ (ObjectProperty.homMk F) fun x hx ↦ by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact isZero_pointStalk (M := M) (inferInstanceAs (Subsingleton PUnit))
  exact (subsingleton_of_isZero hz 1).elim v 0

/-- `(E, ℚ)` on `Fin 2`, `E = ℤ`. -/
def kBad : modModel.D (Fin 2) := ![𝟙_ ModLift, ratM]

/-- `δ₁ = (0, E)` on `Fin 2`, supported off `U = {0}`. -/
def deltaOne : modModel.D (Fin 2) := ![zeroM, 𝟙_ ModLift]

/-- The perversity `{(E, ℚ), δ₁}`. -/
def pervBad : ObjectProperty (modModel.D (Fin 2)) := fun M ↦ M = kBad ∨ M = deltaOne

/-- `δ₁ ⊂ (E, ℚ)`, the inclusion `ℤ ⊂ ℚ` at `1`. -/
def deltaOneIncl : deltaOne ⟶ kBad := fun i ↦
  Fin.cases (motive := fun i ↦ deltaOne i ⟶ kBad i) (modZero _ _)
    (fun j ↦ Fin.cases (motive := fun j ↦ deltaOne j.succ ⟶ kBad j.succ)
      (modHom (Algebra.linearMap ℤ ℚ)) (fun k ↦ k.elim0) j) i

/-- `(E, ℚ)` restricts to `E` on `U = {0}` and is perverse, but it is not an intersection complex:
its perverse subobject `δ₁ = (0, E)` is supported off `U`.
Catalogue: nt-def-intersection-complex-sheaf-on-the-quotient-chtouca-stack. -/
theorem intersectionComplex_obj_ne_of_subobject (d : ℤ)
    (ic : IntersectionComplex modModel U0 d pervBad) : ic.obj ≠ kBad := by
  obtain ⟨obj, perv_obj, -, -, isZero_of_mono, -⟩ := ic
  rintro (h : obj = kBad)
  subst h
  have := mono_homMk_fin_two (A := ⟨deltaOne, Or.inr rfl⟩) (B := ⟨kBad, perv_obj⟩) deltaOneIncl
    (inferInstanceAs (Subsingleton PUnit)) fun g k e ↦
      ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun v ↦
        Int.cast_injective (α := ℚ) (congrArg (fun f ↦ f.down.hom v) e)))
  have hz := isZero_of_mono ⟨deltaOne, Or.inr rfl⟩ (ObjectProperty.homMk deltaOneIncl)
    fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact isZero_pointStalk (M := deltaOne) (inferInstanceAs (Subsingleton PUnit))
  exact one_ne_zero (α := ℤ) ((subsingleton_of_isZero hz 1).elim _ _)

/-- For `U = {0} ⊊ Fin 2` and the perversity `{(E, ℚ), δ₁}` there is no intersection complex:
`(E, ℚ)` has the perverse subobject `δ₁` supported off `U`, and `δ₁` is zero on `U`, not `E[d]`.
Catalogue: nt-def-intersection-complex-sheaf-on-the-quotient-chtouca-stack. -/
theorem isEmpty_intersectionComplex_pervBad (d : ℤ) :
    IsEmpty (IntersectionComplex modModel U0 d pervBad) := by
  refine ⟨fun ic ↦ ?_⟩
  rcases (ic.perv_obj : ic.obj = kBad ∨ ic.obj = deltaOne) with h | h
  · exact intersectionComplex_obj_ne_of_subobject d ic h
  · have hs : Subsingleton (car (ic.obj 0)) := by
      rw [h]
      exact inferInstanceAs (Subsingleton PUnit)
    have e := congrArg (fun f ↦ (f ⟨0, rfl⟩).down.hom (1 : ℤ)) ic.restrictIso.inv_hom_id
    exact one_ne_zero (α := ℤ) (e.symm.trans ((congrArg (ic.restrictIso.hom ⟨0, rfl⟩).down.hom
      (hs.elim _ 0)).trans (map_zero _)))

/-- `Hom(ℚ, ℤ) = 0`. -/
lemma addMonoidHom_rat_int (φ : ℚ →+ ℤ) (q : ℚ) : φ q = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (φ q).natAbs + 1 := ⟨_, rfl⟩
  have hq : ((n : ℤ) • (q / n) : ℚ) = q := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ q (Nat.cast_ne_zero.2 (by omega))]
  have h : φ q = (n : ℤ) * φ (q / n) := by
    conv_lhs => rw [← hq]
    rw [map_zsmul, smul_eq_mul]
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, h⟩ ?_
  rw [Int.natAbs_natCast]
  omega

/-- No nonzero morphism `(E, ℚ) ⟶ δ₁` (`Hom_ℤ(ℚ, ℤ) = 0`), so in
`intersectionComplex_obj_ne_of_subobject` only `isZero_of_mono` excludes `(E, ℚ)`. -/
theorem subsingleton_hom_kBad_deltaOne : Subsingleton (kBad ⟶ deltaOne) := by
  refine ⟨fun f g ↦ funext fun i ↦ ?_⟩
  fin_cases i
  · exact ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  · refine ULift.ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun q ↦ ?_))
    exact (addMonoidHom_rat_int (f 1).down.hom.toAddMonoidHom q).trans
      (addMonoidHom_rat_int (g 1).down.hom.toAddMonoidHom q).symm

/-- The legs `Bool → Fin 2`, `false ↦ 0`, `true ↦ 1`. -/
def legTwo (b : Bool) : Fin 2 := if b then 1 else 0

/-- `Fr : Bool → Fin 2`, `false ↦ 1`, `true ↦ 0`. -/
def frTwo (b : Bool) : Fin 2 := if b then 0 else 1

/-- `frTwo` lies over `Frob_J = Fin.rev` (legs `id` on `Fin 2` and `legTwo` on `Bool`). -/
theorem frTwo_over : ∀ b, (id : Fin 2 → Fin 2) (frTwo b) = Fin.rev (legTwo b) := by
  decide

/-- `frTwo⁻¹({0}) ⊆ {true}`. -/
theorem frTwo_preimage : frTwo ⁻¹' U0 ⊆ ({true} : Set Bool) := by
  intro b hb
  cases b
  · exact ((show frTwo false ≠ 0 by decide) hb).elim
  · rfl

/-- The automorphism `−1` of an object of the module model. -/
def negIso {X : Type} (K : modModel.D X) : K ≅ K :=
  Pi.isoMk fun _ ↦ modIso (LinearEquiv.neg ℤ)

/-- In the module model, whose `pullComp` are identities, `F_J` between two spaces `Z₁`, `Z₂` is
the base change isomorphism, then `p₂_!` of the comparison `φ : Fr^*K₁ ≅ K₂` restricted to
`Fr⁻¹(Cht^{≤µ})`, then the extension map.
Catalogue: nt-con-action-of-partial-frobenius-morphisms-on-cohomology-sheaves. -/
theorem partialFrobeniusAction_id {Z₁ Z₂ B : Type} (p₁ : Z₁ → B) (p₂ : Z₂ → B) (fr : Z₂ → Z₁)
    (frobJ : B → B) (hfr : ∀ z, p₁ (fr z) = frobJ (p₂ z)) (trunc : Set Z₁) (trunc' : Set Z₂)
    (htr : fr ⁻¹' trunc ⊆ trunc') (K₁ : modModel.D Z₁) (K₂ : modModel.D Z₂)
    (φ : (modModel.pull (TypeCat.ofHom fr)).obj K₁ ≅ K₂)
    (bc : (modModel.pull (TypeCat.ofHom frobJ)).obj ((cohomologySheaf modModel p₁ trunc).obj K₁) ≅
      (modModel.pushShriek (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) ↦ p₂ z)).obj
        ((modModel.pull (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) ↦ (⟨fr z, z.2⟩ : trunc))).obj
          ((modModel.pull (TypeCat.ofHom (Subtype.val : trunc → Z₁))).obj K₁)))
    (ext : (modModel.pushShriek (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) ↦ p₂ z)).obj
        ((modModel.pull (TypeCat.ofHom (Set.inclusion htr))).obj
          ((modModel.pull (TypeCat.ofHom (Subtype.val : trunc' → Z₂))).obj K₂)) ⟶
      (cohomologySheaf modModel p₂ trunc').obj K₂) :
    partialFrobeniusAction modModel p₁ p₂ fr frobJ hfr trunc trunc' htr K₁ K₂ φ bc ext =
      bc.hom ≫ (modModel.pushShriek (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) ↦ p₂ z)).map
        ((modModel.pull (TypeCat.ofHom (Subtype.val : ↥(fr ⁻¹' trunc) → Z₂))).map φ.hom) ≫ ext := by
  rfl

/-- In the module model, for `K₂ = Fr^*K₁` and the identity comparison, `F_J = ext ∘ bc`.
Catalogue: nt-con-action-of-partial-frobenius-morphisms-on-cohomology-sheaves. -/
theorem partialFrobeniusAction_id_one {Z₁ Z₂ B : Type} (p₁ : Z₁ → B) (p₂ : Z₂ → B)
    (fr : Z₂ → Z₁) (frobJ : B → B) (hfr : ∀ z, p₁ (fr z) = frobJ (p₂ z)) (trunc : Set Z₁)
    (trunc' : Set Z₂) (htr : fr ⁻¹' trunc ⊆ trunc') (K₁ : modModel.D Z₁)
    (bc : (modModel.pull (TypeCat.ofHom frobJ)).obj ((cohomologySheaf modModel p₁ trunc).obj K₁) ≅
      (modModel.pushShriek (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) ↦ p₂ z)).obj
        ((modModel.pull (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) ↦ (⟨fr z, z.2⟩ : trunc))).obj
          ((modModel.pull (TypeCat.ofHom (Subtype.val : trunc → Z₁))).obj K₁)))
    (ext : (modModel.pushShriek (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) ↦ p₂ z)).obj
        ((modModel.pull (TypeCat.ofHom (Set.inclusion htr))).obj
          ((modModel.pull (TypeCat.ofHom (Subtype.val : trunc' → Z₂))).obj
            ((modModel.pull (TypeCat.ofHom fr)).obj K₁))) ⟶
      (cohomologySheaf modModel p₂ trunc').obj ((modModel.pull (TypeCat.ofHom fr)).obj K₁)) :
    partialFrobeniusAction modModel p₁ p₂ fr frobJ hfr trunc trunc' htr K₁ _ (Iso.refl _) bc ext =
      bc.hom ≫ ext :=
  (partialFrobeniusAction_id p₁ p₂ fr frobJ hfr trunc trunc' htr K₁ _ (Iso.refl _) bc ext).trans
    rfl

/-- Two distinct spaces: `Fr : Z₂ = Bool → Z₁ = Fin 2` (`true ↦ 0`, `false ↦ 1`) over
`Frob_J = rev` on `B = Fin 2`, `Cht^{≤µ} = {0} ⊆ Z₁`, `Cht^{≤µ''} = {true} ⊆ Z₂`,
`K₁ = (E, ℚ)`, `K₂ = Fr^*K₁` and the comparison `−1`: `F_J` is `bc`, then `p₂_!(−1)`, then `ext`.
Catalogue: nt-con-action-of-partial-frobenius-morphisms-on-cohomology-sheaves. -/
theorem partialFrobeniusAction_two_spaces
    (bc : (modModel.pull (TypeCat.ofHom (Fin.rev : Fin 2 → Fin 2))).obj
        ((cohomologySheaf modModel (id : Fin 2 → Fin 2) U0).obj kBad) ≅
      (modModel.pushShriek (TypeCat.ofHom fun z : ↥(frTwo ⁻¹' U0) ↦ legTwo z)).obj
        ((modModel.pull (TypeCat.ofHom fun z : ↥(frTwo ⁻¹' U0) ↦ (⟨frTwo z, z.2⟩ : U0))).obj
          ((modModel.pull (TypeCat.ofHom (Subtype.val : U0 → Fin 2))).obj kBad)))
    (ext : (modModel.pushShriek (TypeCat.ofHom fun z : ↥(frTwo ⁻¹' U0) ↦ legTwo z)).obj
        ((modModel.pull (TypeCat.ofHom (Set.inclusion frTwo_preimage))).obj
          ((modModel.pull (TypeCat.ofHom (Subtype.val : ({true} : Set Bool) → Bool))).obj
            ((modModel.pull (TypeCat.ofHom frTwo)).obj kBad))) ⟶
      (cohomologySheaf modModel legTwo {true}).obj
        ((modModel.pull (TypeCat.ofHom frTwo)).obj kBad)) :
    partialFrobeniusAction modModel id legTwo frTwo Fin.rev frTwo_over U0 {true} frTwo_preimage
        kBad _ (negIso _) bc ext =
      bc.hom ≫ (modModel.pushShriek (TypeCat.ofHom fun z : ↥(frTwo ⁻¹' U0) ↦ legTwo z)).map
        (negIso ((modModel.pull (TypeCat.ofHom fun z : ↥(frTwo ⁻¹' U0) ↦ frTwo z.1)).obj
          kBad)).hom ≫ ext :=
  rfl

end ChtoucaCohomologySanity
