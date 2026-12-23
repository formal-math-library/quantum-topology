/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Locality
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.SectionsGenerator
import Mathlib.Algebra.Homology.Single

/-!
# Homomorphisms out of the free module on an open

The complex of homomorphisms out of the free module on an open `U`, placed in degree `q`, into
`I` is the direct image from `U` of `I`, re-indexed by `q`, with the second action. Maps out of
such a free module are given by their values on the generator, and cohomologous values give
homotopic maps.

## Main definitions

* `ClassicalLanglands.SheafHomComplex.generatorValue`: the comparison.
* `ClassicalLanglands.SheafHomComplex.generatorMap`: the map given by a value.
-/

noncomputable section

universe v u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement
  SheafOfModules

namespace CochainComplex

variable {C : Type*} [Category C] [Preadditive C]

/-- A complex with the degrees moved by `q`, with the same differentials. -/
@[simps]
def reindex (K : CochainComplex C ℤ) (q : ℤ) : CochainComplex C ℤ where
  X a := K.X (q + a)
  d a b := K.d (q + a) (q + b)
  shape a b h := K.shape _ _ fun h' : q + a + 1 = q + b => h (by change a + 1 = b; omega)
  d_comp_d' _ _ _ _ _ := K.d_comp_d _ _ _

/-- A map between complexes with the degrees moved by `q`. -/
@[simps]
def reindexMap {K L : CochainComplex C ℤ} (f : K ⟶ L) (q : ℤ) : reindex K q ⟶ reindex L q where
  f a := f.f (q + a)
  comm' a b _ := f.comm _ _

instance {K L : CochainComplex C ℤ} (f : K ⟶ L) (q : ℤ) [IsIso f] : IsIso (reindexMap f q) :=
  have : ∀ a, IsIso ((reindexMap f q).f a) := fun a =>
    inferInstanceAs (IsIso ((HomologicalComplex.eval C (ComplexShape.up ℤ) (q + a)).map f))
  HomologicalComplex.Hom.isIso_of_components _

/-- Moving the degrees keeps quasi-isomorphisms. -/
theorem quasiIso_reindexMap {A : Type*} [Category A] [Abelian A] {K L : CochainComplex A ℤ}
    (f : K ⟶ L) (q : ℤ) [QuasiIso f] : QuasiIso (reindexMap f q) := by
  refine ⟨fun a => ?_⟩
  have h : QuasiIsoAt f (q + a) := inferInstance
  rw [quasiIsoAt_iff' f (q + (a - 1)) (q + a) (q + (a + 1)) (by simp; omega) (by simp; omega)] at h
  rw [quasiIsoAt_iff' _ (a - 1) a (a + 1) (by simp) (by simp)]
  exact h

end CochainComplex

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R S E : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ) (U : Opens T)

variable (R) in
/-- The free module on `U` placed in one degree. -/
def generatorComplex (q : ℤ) : CochainComplex (SheafOfModules.{u} R) ℤ :=
  (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) q).obj (freeOn R U)

/-- The projection of the complex to the free module. -/
def generatorIso (q : ℤ) : (generatorComplex R U q).X q ≅ freeOn R U :=
  HomologicalComplex.singleObjXSelf _ q _

/-- The generator. -/
def generator (q : ℤ) : ((generatorComplex R U q).X q).val.obj (op U) :=
  (generatorIso U q).inv.val.app (op U) (freeOnSection R U)

theorem generatorIso_generator (q : ℤ) :
    (generatorIso (R := R) U q).hom.val.app (op U) (generator U q) = freeOnSection R U :=
  congrArg (fun f : freeOn R U ⟶ freeOn R U => f.val.app (op U) (freeOnSection R U))
    (generatorIso (R := R) U q).inv_hom_id

/-- Maps out of the free module are determined by the generator. -/
theorem generator_hom_ext {q : ℤ} {M : SheafOfModules.{u} R}
    {f g : (generatorComplex R U q).X q ⟶ M}
    (h : f.val.app (op U) (generator U q) = g.val.app (op U) (generator U q)) : f = g :=
  (cancel_epi (generatorIso (R := R) U q).inv).1 (sectionHom_ext U h)

theorem generatorComplex_d (q i j : ℤ) : (generatorComplex R U q).d i j = 0 :=
  rfl

theorem hom_generatorComplex_eq_zero {q p : ℤ} (hp : p ≠ q) {M : SheafOfModules.{u} R}
    (f : (generatorComplex R U q).X p ⟶ M) : f = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp).eq_of_src _ _

/-- The direct image from `U` of `I` with the second action. -/
def secondTarget (ψ : S ⟶ E) : CochainComplex (SheafOfModules.{u} S) ℤ :=
  target ψ I U

variable {U}

/-- The value on the generator of a cochain out of the free module. -/
def valueAt {q a : ℤ} (V : Opens T) (z : Sections I (generatorComplex R U q) a φ V) (m : ℤ)
    (h : q + a = m) : (I.X m).val.obj (op (U ⊓ V)) :=
  restrictSection (I.X m) (le_inf inf_le_right inf_le_left : U ⊓ V ≤ V ⊓ U)
    ((z.v q m h).val.app (op U) (generator U q))

theorem valueAt_add {q a : ℤ} (V : Opens T)
    (z z' : Sections I (generatorComplex R U q) a φ V) (m : ℤ) (h : q + a = m) :
    valueAt I V (z + z') m h = valueAt I V z m h + valueAt I V z' m h := by
  refine Eq.trans ?_ (map_add (restrictSection (I.X m) _) _ _)
  refine congrArg (restrictSection (I.X m) _) ?_
  rw [HomComplex.Cochain.add_v]
  rfl

theorem valueAt_restrict {q a : ℤ} {V V' : Opens T} (hV : V' ≤ V)
    (z : Sections I (generatorComplex R U q) a φ V) (m : ℤ) (h : q + a = m) :
    valueAt I V' (restrictCochain I _ a hV z) m h =
      restrictSection (I.X m) (inf_le_inf_left U hV) (valueAt I V z m h) := by
  refine (congrArg (fun f : (generatorComplex R U q).X q ⟶ (target φ I V').X m =>
    restrictSection (I.X m) _ (f.val.app (op U) (generator U q)))
      (restrictCochain_v I _ a hV z q m h)).trans ?_
  exact (restrictSection_restrictSection (I.X m) _ (inf_le_inf_right U hV) _).trans
    (restrictSection_restrictSection (I.X m) _ _ _).symm

theorem valueAt_smul {q a : ℤ} {V : Opens T} (P : S.obj.obj (op V))
    (z : Sections I (generatorComplex R U q) a φ V) (m : ℤ) (h : q + a = m) :
    valueAt I V (z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I V P)) (add_zero a)) m h =
      ψ.hom.app (op (U ⊓ V)) (S.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op P) •
        valueAt I V z m h := by
  refine (congrArg (fun f : (generatorComplex R U q).X q ⟶ (target φ I V).X m =>
    restrictSection (I.X m) _ (f.val.app (op U) (generator U q)))
      (HomComplex.Cochain.comp_zero_cochain_v _ _ _ _ _)).trans ?_
  refine (map_smul_action (I.X m) _ _ ((z.v q m h).val.app (op U) (generator U q))).trans ?_
  exact congrArg (fun r => ψ.hom.app (op (U ⊓ V)) r • valueAt I V z m h) (map_map_operators _ _ P)

/-- The value on the generator, as a map of sheaves in one degree. -/
def generatorValueX (q a : ℤ) :
    cochainSheaf hcomm I (generatorComplex R U q) a ⟶ (reindex (secondTarget I U ψ) q).X a :=
  ⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun z : Sections I (generatorComplex R U q) a φ V.unop =>
          (valueAt I V.unop z (q + a) rfl : (I.X (q + a)).val.obj (op (U ⊓ V.unop))))
        fun z z' => valueAt_add I V.unop z z' (q + a) rfl)
      naturality := fun V V' i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun z : Sections I (generatorComplex R U q) a φ V.unop =>
          valueAt_restrict I i.unop.le z (q + a) rfl) }
    fun V r (z : Sections I (generatorComplex R U q) a φ V.unop) =>
      valueAt_smul hcomm I r z (q + a) rfl⟩

theorem generatorValueX_apply (q a : ℤ) (V : (Opens T)ᵒᵖ)
    (z : Sections I (generatorComplex R U q) a φ V.unop) :
    ((generatorValueX hcomm I q a).val.app V z : (I.X (q + a)).val.obj (op (U ⊓ V.unop))) =
      valueAt I V.unop z (q + a) rfl :=
  rfl

theorem valueAt_δ {q a : ℤ} (V : Opens T) (z : Sections I (generatorComplex R U q) a φ V) :
    valueAt I V (HomComplex.δ a (a + 1) z) (q + (a + 1)) rfl =
      (I.d (q + a) (q + (a + 1))).val.app (op (U ⊓ V)) (valueAt I V z (q + a) rfl) := by
  have e : (HomComplex.δ a (a + 1) z).v q (q + (a + 1)) rfl =
      z.v q (q + a) rfl ≫ (target φ I V).d (q + a) (q + (a + 1)) := by
    rw [HomComplex.δ_v a (a + 1) rfl z q _ rfl (q + a) (q + 1) (by omega) rfl, generatorComplex_d,
      zero_comp, smul_zero, add_zero]
  refine (congrArg (fun f : (generatorComplex R U q).X q ⟶ (target φ I V).X _ =>
    restrictSection (I.X (q + (a + 1))) _ (f.val.app (op U) (generator U q))) e).trans ?_
  exact restrictSection_app (I.d (q + a) (q + (a + 1))) _
    ((z.v q (q + a) rfl).val.app (op U) (generator U q))

/-- **Homomorphisms out of the free module on `U`** take their value on the generator. -/
def generatorValue (q : ℤ) :
    complex hcomm I (generatorComplex R U q) ⟶ reindex (secondTarget I U ψ) q where
  f a := generatorValueX hcomm I q a
  comm' a b h := by
    obtain rfl : a + 1 = b := h
    exact SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
      (LinearMap.ext fun z : Sections I (generatorComplex R U q) a φ V.unop =>
        (valueAt_δ I V.unop z).symm))

theorem bijective_valueAt (q a : ℤ) (V : Opens T) :
    Function.Bijective fun z : Sections I (generatorComplex R U q) a φ V =>
      valueAt I V z (q + a) rfl := by
  constructor
  · intro z z' h
    refine HomComplex.Cochain.ext _ _ fun p m hpm => ?_
    by_cases hp : p = q
    · subst hp
      obtain rfl : m = p + a := hpm.symm
      refine generator_hom_ext U ?_
      have h' := congrArg (restrictSection (I.X (p + a))
        (le_inf inf_le_right inf_le_left : V ⊓ U ≤ U ⊓ V)) h
      exact (((restrictSection_restrictSection (I.X (p + a)) _ _ _).trans
        (restrictSection_self _ _)).symm.trans h').trans
          ((restrictSection_restrictSection (I.X (p + a)) _ _ _).trans (restrictSection_self _ _))
    · exact (hom_generatorComplex_eq_zero U hp _).trans (hom_generatorComplex_eq_zero U hp _).symm
  · intro t
    let s : ((target φ I V).X (q + a)).val.obj (op U) :=
      restrictSection (I.X (q + a)) (le_inf inf_le_right inf_le_left : V ⊓ U ≤ U ⊓ V) t
    refine ⟨HomComplex.Cochain.single ((generatorIso (R := R) U q).hom ≫ sectionHom U s) a, ?_⟩
    refine (congrArg (fun f : (generatorComplex R U q).X q ⟶ (target φ I V).X (q + a) =>
      restrictSection (I.X (q + a)) _ (f.val.app (op U) (generator U q)))
        (HomComplex.Cochain.single_v _ a rfl)).trans ?_
    have e : ((generatorIso (R := R) U q).hom ≫ sectionHom U s).val.app (op U) (generator U q) =
        s := (congrArg ((sectionHom U s).val.app (op U)) (generatorIso_generator U q)).trans
          (sectionHom_app U s)
    exact (congrArg (restrictSection (I.X (q + a)) _) e).trans
      ((restrictSection_restrictSection (I.X (q + a)) _ _ t).trans (restrictSection_self _ t))

instance (q : ℤ) : IsIso (generatorValue hcomm I (U := U) q) :=
  have : ∀ a, IsIso ((generatorValue hcomm I (U := U) q).f a) := fun a =>
    isIso_of_stalkAb _ fun x => isIso_stalkAb_map_of_bijective ⊤ _
      (fun V _ => bijective_valueAt I q a V) trivial
  HomologicalComplex.Hom.isIso_of_components _

section Map

variable {C : CochainComplex (SheafOfModules.{u} R) ℤ} {p : ℤ}

/-- The map out of the free module on `U` in degree `p` with a closed value on the generator. -/
def generatorMap (x : (C.X p).val.obj (op U))
    (hx : ∀ j, (C.d p j).val.app (op U) x = 0) : generatorComplex R U p ⟶ C :=
  HomologicalComplex.mkHomFromSingle (sectionHom U x) fun j _ => by
    rw [sectionHom_comp]
    exact sectionHom_ext U ((sectionHom_app U _).trans (hx j))

theorem generatorMap_generator (x : (C.X p).val.obj (op U))
    (hx : ∀ j, (C.d p j).val.app (op U) x = 0) :
    ((generatorMap x hx).f p).val.app (op U) (generator U p) = x := by
  have e : (generatorMap x hx).f p = (generatorIso U p).hom ≫ sectionHom U x :=
    HomologicalComplex.mkHomFromSingle_f _ _
  rw [e]
  exact (congrArg ((sectionHom U x).val.app (op U)) (generatorIso_generator U p)).trans
    (sectionHom_app U x)

/-- Maps out of the free module in one degree are determined by their values on the generator. -/
theorem eq_of_generator {f g : generatorComplex R U p ⟶ C}
    (h : (f.f p).val.app (op U) (generator U p) = (g.f p).val.app (op U) (generator U p)) :
    f = g :=
  HomologicalComplex.from_single_hom_ext (generator_hom_ext U h)

/-- Maps with cohomologous values on the generator are homotopic. -/
theorem nonempty_homotopy_of_generator (f g : generatorComplex R U p ⟶ C)
    (y : (C.X (p - 1)).val.obj (op U))
    (h : (f.f p).val.app (op U) (generator U p) =
      (C.d (p - 1) p).val.app (op U) y + (g.f p).val.app (op U) (generator U p)) :
    Nonempty (Homotopy f g) := by
  refine ⟨(HomComplex.Cochain.equivHomotopy f g).symm
    ⟨HomComplex.Cochain.single ((generatorIso U p).hom ≫ sectionHom U y) (-1), ?_⟩⟩
  refine HomComplex.Cochain.ext₀ _ _ fun i => ?_
  by_cases hi : i = p
  · subst hi
    rw [HomComplex.Cochain.add_v, HomComplex.δ_v (-1) 0 (by omega) _ i i (by omega) (i - 1)
      (i + 1) rfl rfl, generatorComplex_d, zero_comp, smul_zero, add_zero,
      HomComplex.Cochain.single_v, HomComplex.Cochain.ofHom_v, HomComplex.Cochain.ofHom_v]
    refine generator_hom_ext U (h.trans ?_)
    refine congrArg (· + _) (congrArg ((C.d (i - 1) i).val.app (op U)) ?_)
    exact ((congrArg ((sectionHom U y).val.app (op U)) (generatorIso_generator U i)).trans
      (sectionHom_app U y)).symm
  · exact (hom_generatorComplex_eq_zero U hi _).trans (hom_generatorComplex_eq_zero U hi _).symm

end Map

end ClassicalLanglands.SheafHomComplex

end
