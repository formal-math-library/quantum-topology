import Canon.AlgebraicTopology.Spectrum.SModule.ModelStructure
import Canon.AlgebraicTopology.Spectrum.SModule.Basic.Sanity
import Canon.AlgebraicTopology.Spectrum.SModule.Bousfield.Sanity
import Canon.AlgebraicTopology.Spectrum.SModule.CellModule.Sanity
import Canon.Lemmas.ComplementaryLemmas.LocalSubcategory

/-!
# Tests for cell approximations and for localization at a module

* `map_id_homotopic`: a cell approximation functor sends identities to maps homotopic to the
  identity.
* `zeroApprox`, `zeroApproxFunctor`: over based sets, whose levels are indiscrete, every map is a
  weak equivalence, so the zero module approximates every module.
* `cofiberApproxFunctor`: another one, which keeps the one-cell module, a module that is not
  zero, as its own approximation.
* `not_isCellRModule_of_iso`: the sphere over itself is not a cell approximation of itself.
* `homotopyRefl`, `homotopySymm`, `homotopyTrans`: homotopy of maps of `R`-modules is an
  equivalence relation.
* `homotopy_joined`: homotopic maps are joined by paths at every level, so a homotopy is continuous
  in its parameter.
* `stage_apply`: a homotopy between self-maps of the integers, as a module over themselves, runs
  through multiplications, so it never passes through a function such as the absolute value.
* `isEquivalence_eLocalSubcategory`: the E-local objects of the derived category are equivalent to
  the derived category localized at `E`, as soon as all modules have localizations.
* `nonempty_iso_of_isEAcyclic`: the E-acyclic modules become zero in the localized category.
* `isEquivalence_Q_self`, `isLocal_eEquivalences_self`: for `E = R` both categories are the derived
  category.
* `nonempty_eLocalEquivalence_idemFlat`, `isEmpty_iso_selfRModule`: localization at a central
  idempotent.
-/


noncomputable section

namespace CellApproxSanity

open CategoryTheory Limits CoordinateFree unitInterval

section General

universe u v

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra}

/-- The constant homotopy. -/
def homotopyRefl {M N : R.Mod} (f : M ⟶ N) : LSmashStructure.SAlgebra.Mod.Homotopy R f f where
  homotopy :=
    { toTensorHom := ⟨fun V => (f.hom.hom.f.hom.map V).comp ContinuousMap.snd,
        fun V _ => f.hom.hom.f.hom.map_base V,
        fun V W h _ p => f.hom.hom.f.hom.map_structureMap V W h p⟩
      slice_comm := fun _ => f.hom.hom.h
      slice_zero := rfl
      slice_one := rfl }
  stage_comm := fun _ => f.hom.comm

/-- A homotopy run backwards. -/
def homotopySymm {M N : R.Mod} {f g : M ⟶ N} (h : LSmashStructure.SAlgebra.Mod.Homotopy R f g) :
    LSmashStructure.SAlgebra.Mod.Homotopy R g f where
  homotopy :=
    { toTensorHom := ⟨fun V => (h.homotopy.toTensorHom.map V).comp
          (((⟨σ, unitInterval.continuous_symm⟩ : C(I, I)).comp ContinuousMap.fst).prodMk
            ContinuousMap.snd),
        fun V t => h.homotopy.toTensorHom.map_base V (σ t),
        fun V W hVW t p => h.homotopy.toTensorHom.map_structureMap V W hVW (σ t) p⟩
      slice_comm := fun t => h.homotopy.slice_comm (σ t)
      slice_zero := (congrArg h.homotopy.toTensorHom.slice unitInterval.symm_zero).trans
        h.homotopy.slice_one
      slice_one := (congrArg h.homotopy.toTensorHom.slice unitInterval.symm_one).trans
        h.homotopy.slice_zero }
  stage_comm := fun t => h.stage_comm (σ t)

/-- The homotopy of maps of spaces that a homotopy of maps of `S`-modules gives at the level `V`. -/
def levelHomotopy {M N : L.SModule} {f g : M ⟶ N} (h : LSmashStructure.SModule.Homotopy L f g)
    (V : (IndexingSet.univ : IndexingSet U)) :
    ContinuousMap.Homotopy (f.hom.f.hom.map V) (g.hom.f.hom.map V) where
  toContinuousMap := h.toTensorHom.map V
  map_zero_left x := congrArg (fun φ : M.obj.A.obj ⟶ N.obj.A.obj => φ.map V x) h.slice_zero
  map_one_left x := congrArg (fun φ : M.obj.A.obj ⟶ N.obj.A.obj => φ.map V x) h.slice_one

/-- Two homotopies one after the other, without the actions. -/
def transTensorHom {M N : L.SModule} {f g k : M ⟶ N} (h : LSmashStructure.SModule.Homotopy L f g)
    (h' : LSmashStructure.SModule.Homotopy L g k) : TensorHom I M.obj.A.obj N.obj.A.obj where
  map V := ((levelHomotopy h V).trans (levelHomotopy h' V)).toContinuousMap
  map_base V t := by
    refine (ContinuousMap.Homotopy.trans_apply _ _ (t, _)).trans ?_
    split_ifs
    exacts [h.toTensorHom.map_base V _, h'.toTensorHom.map_base V _]
  map_structureMap V W hVW t p := by
    refine (ContinuousMap.Homotopy.trans_apply _ _ (t, _)).trans ?_
    have e : ((levelHomotopy h V).trans (levelHomotopy h' V)).toContinuousMap (t, p.1) = _ :=
      ContinuousMap.Homotopy.trans_apply (levelHomotopy h V) (levelHomotopy h' V) (t, p.1)
    rw [e]
    split_ifs
    exacts [h.toTensorHom.map_structureMap V W hVW _ p,
      h'.toTensorHom.map_structureMap V W hVW _ p]

theorem slice_transTensorHom {M N : L.SModule} {f g k : M ⟶ N}
    (h : LSmashStructure.SModule.Homotopy L f g) (h' : LSmashStructure.SModule.Homotopy L g k)
    (t : I) : (∃ s, (transTensorHom h h').slice t = h.toTensorHom.slice s) ∨
      ∃ s, (transTensorHom h h').slice t = h'.toTensorHom.slice s := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · refine .inl ⟨⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩,
      Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x => ?_)⟩
    exact (ContinuousMap.Homotopy.trans_apply (levelHomotopy h V) (levelHomotopy h' V)
      (t, x)).trans (dif_pos ht)
  · refine .inr ⟨⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩,
      Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x => ?_)⟩
    exact (ContinuousMap.Homotopy.trans_apply (levelHomotopy h V) (levelHomotopy h' V)
      (t, x)).trans (dif_neg ht)

/-- Two homotopies of maps of `S`-modules one after the other. -/
def smoduleHomotopyTrans {M N : L.SModule} {f g k : M ⟶ N}
    (h : LSmashStructure.SModule.Homotopy L f g) (h' : LSmashStructure.SModule.Homotopy L g k) :
    LSmashStructure.SModule.Homotopy L f k where
  toTensorHom := transTensorHom h h'
  slice_comm t := by
    rcases slice_transTensorHom h h' t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs]
      exact h.slice_comm s
    · rw [hs]
      exact h'.slice_comm s
  slice_zero := Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
    ((levelHomotopy h V).trans (levelHomotopy h' V)).map_zero_left x)
  slice_one := Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
    ((levelHomotopy h V).trans (levelHomotopy h' V)).map_one_left x)

theorem stage_smoduleHomotopyTrans {M N : L.SModule} {f g k : M ⟶ N}
    (h : LSmashStructure.SModule.Homotopy L f g) (h' : LSmashStructure.SModule.Homotopy L g k)
    (t : I) : (∃ s, (smoduleHomotopyTrans h h').stage t = h.stage s) ∨
      ∃ s, (smoduleHomotopyTrans h h').stage t = h'.stage s :=
  (slice_transTensorHom h h' t).imp
    (fun ⟨s, hs⟩ => ⟨s, Monad.Algebra.Hom.ext (ObjectProperty.hom_ext _ hs)⟩)
    fun ⟨s, hs⟩ => ⟨s, Monad.Algebra.Hom.ext (ObjectProperty.hom_ext _ hs)⟩

/-- Homotopy of maps of `R`-modules is transitive: one homotopy after another, each at double
speed. -/
def homotopyTrans {M N : R.Mod} {f g k : M ⟶ N} (h : LSmashStructure.SAlgebra.Mod.Homotopy R f g)
    (h' : LSmashStructure.SAlgebra.Mod.Homotopy R g k) :
    LSmashStructure.SAlgebra.Mod.Homotopy R f k where
  homotopy := smoduleHomotopyTrans h.homotopy h'.homotopy
  stage_comm t := by
    rcases stage_smoduleHomotopyTrans h.homotopy h'.homotopy t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs]
      exact h.stage_comm s
    · rw [hs]
      exact h'.stage_comm s

/-- Homotopic maps of `R`-modules are joined by paths at every level. -/
theorem homotopy_joined {M N : R.Mod} {f g : M ⟶ N}
    (h : LSmashStructure.SAlgebra.Mod.Homotopy R f g)
    (V : (IndexingSet.univ : IndexingSet U)) (x : M.obj.carrier.A.obj.space V) :
    Joined (f.hom.hom.f.hom.map V x) (g.hom.hom.f.hom.map V x) :=
  LSmashStructure.SModule.Homotopy.nonempty_path L h.homotopy V x

/-- The identity of `ΓM` is homotopic to `Γ(𝟙)`. -/
theorem map_id_homotopic (F : LSmashStructure.SAlgebra.WhiteheadCellApproxFunctor R) (M : R.Mod) :
    Nonempty (LSmashStructure.SAlgebra.Mod.Homotopy R (𝟙 (F.approx M).obj) (F.map (𝟙 M))) := by
  refine F.map_unique (𝟙 M) (𝟙 _) ?_
  rw [Category.id_comp, Category.comp_id]
  exact ⟨homotopyRefl _⟩

end General

open BasedSetModel CellModuleSanity

open scoped Classical

/-- Over based sets every map of `𝕃`-spectra is a weak equivalence. -/
theorem isWeakEquivalence {M N : Alg} (f : M ⟶ N) : Spectrum.IsWeakEquivalence f.f := by
  have hsub : ∀ (P : Alg) (V : univR0) (k : ℕ) (x : P.A.obj.space V),
      Subsingleton (HomotopyGroup (Fin k) (P.A.obj.space V) x) := fun P V k x =>
    ⟨fun a b => by
      induction a using Quotient.inductionOn' with
      | h p =>
        induction b using Quotient.inductionOn' with
        | h q =>
          exact Quotient.sound' ⟨{
            toFun := fun z => if z.1 = 1 then q z.2 else p z.2
            continuous_toFun := continuous_into P V _
            map_zero_left := fun y => if_neg zero_ne_one
            map_one_left := fun y => if_pos rfl
            prop' := fun t y hy => by
              change (if _ then _ else _) = _
              split_ifs with h
              · exact (q.2 y hy).trans (p.2 y hy).symm
              · rfl }⟩⟩
  intro V k x
  exact ⟨fun a b _ => (hsub M V k x).elim a b,
    fun b => ⟨Quotient.mk'' ⟨.const _ x, fun _ _ => rfl⟩, (hsub N V k _).elim _ b⟩⟩

/-- Over based sets the zero module is a cell approximation of every module. -/
def zeroApprox (M : sphereAlgebra.Mod) : LSmashStructure.SAlgebra.CellApprox sphereAlgebra M where
  obj := zeroModule
  isCell := isCellRModule_of_isInitial _ isInitialZero
  hom := fromZero M
  weq := isWeakEquivalence _

/-- A homotopy between any two maps into a based set with indiscrete levels. -/
def jumpHomotopy {M N : sphereAlgebra.Mod} (f g : M ⟶ N) :
    LSmashStructure.SAlgebra.Mod.Homotopy sphereAlgebra f g :=
  let stage : I → (M ⟶ N) := fun t => if t = 1 then g else f
  { homotopy :=
      { toTensorHom :=
          { map := fun V => ⟨fun p => (stage p.1).hom.hom.f.hom.map V p.2,
              continuous_into N.obj.carrier V _⟩
            map_base := fun V t => (stage t).hom.hom.f.hom.map_base V
            map_structureMap := fun V W h t p =>
              (stage t).hom.hom.f.hom.map_structureMap V W h p }
        slice_comm := fun t => (stage t).hom.hom.h
        slice_zero := Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
          congrArg (fun m : M ⟶ N => m.hom.hom.f.hom.map V x)
            (if_neg zero_ne_one : stage 0 = f))
        slice_one := Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
          congrArg (fun m : M ⟶ N => m.hom.hom.f.hom.map V x) (if_pos rfl : stage 1 = g)) }
    stage_comm := fun t => (stage t).hom.comm }

/-- The cell approximation functor over based sets. -/
def zeroApproxFunctor : LSmashStructure.SAlgebra.WhiteheadCellApproxFunctor sphereAlgebra where
  approx := zeroApprox
  map _ := 𝟙 zeroModule
  map_comm _ := ⟨jumpHomotopy _ _⟩
  map_unique _ _ _ := ⟨jumpHomotopy _ _⟩

/-- Approximations that keep the one-cell module and send the other modules to zero. -/
def cofiberApprox (M : sphereAlgebra.Mod) : LSmashStructure.SAlgebra.CellApprox sphereAlgebra M :=
  if h : M = cofiber then
    h ▸ { obj := cofiber, isCell := isCellRModule_cofiber, hom := 𝟙 cofiber,
          weq := isWeakEquivalence _ }
  else zeroApprox M

/-- A cell approximation functor over based sets whose value at the one-cell module is that
module and so is not zero. -/
def cofiberApproxFunctor : LSmashStructure.SAlgebra.WhiteheadCellApproxFunctor sphereAlgebra where
  approx := cofiberApprox
  map {_ N} _ := homOfMap (toMk _ (Z := PUnit) (z := PUnit.unit) (fun _ => PUnit.unit) rfl ≫ ofMk
    (cofiberApprox N).obj.obj.carrier (z := PUnit.unit)
    (fun _ => pt (cofiberApprox N).obj.obj.carrier) rfl)
  map_comm _ := ⟨jumpHomotopy _ _⟩
  map_unique _ _ _ := ⟨jumpHomotopy _ _⟩

theorem cofiberApproxFunctor_obj_ne_zero :
    ∃ z : car (cofiberApproxFunctor.approx cofiber).obj.obj.carrier,
      z ≠ pt (cofiberApproxFunctor.approx cofiber).obj.obj.carrier := by
  have h : (cofiberApprox cofiber).obj = cofiber := by rw [cofiberApprox, dif_pos rfl]
  change ∃ z : car (cofiberApprox cofiber).obj.obj.carrier, z ≠ pt _
  rw [h]
  exact cofiber_ne_zero

/-- The sphere over itself, with its identity, is not a cell approximation of itself. -/
theorem not_isCellRModule_of_iso
    (Γ : LSmashStructure.SAlgebra.CellApprox sphereAlgebra sphereModule) :
    Γ.obj ≠ sphereModule :=
  fun h => not_isCellRModule_selfRModule (h ▸ Γ.isCell)

/-- The integers as a module over themselves. -/
abbrev intModule : intSAlgebra.Mod := pointedSmash.selfRModule intSAlgebra

/-- Every stage of a homotopy between self-maps of the integers is a multiplication: its value at
`a` is `a` times its value at `1`. -/
theorem stage_apply (f g : intModule ⟶ intModule)
    (h : LSmashStructure.SAlgebra.Mod.Homotopy intSAlgebra f g) (t : I) (a : ℤ) :
    fn (M := intAlg) (N := intAlg) (h.homotopy.stage t) a =
      a * fn (M := intAlg) (N := intAlg) (h.homotopy.stage t) (1 : ℤ) := by
  let k : intAlg ⟶ intAlg := h.homotopy.stage t
  change fn k a = a * fn k (1 : ℤ)
  rcases eq_or_ne a 0 with rfl | ha
  · exact (fn_base k).trans (zero_mul _).symm
  have hk : smMap (𝟙 intAlg) k ≫ intMul = intMul ≫ k := h.stage_comm t
  have := congrArg (fun m => fn m (some (⟨a, ha⟩, intOne))) hk
  simp only [fn_comp, fn_smMap, Option.bind_some, fo_id, fn_intMul_some] at this
  rw [fo_eq] at this
  by_cases h1 : fn k (1 : ℤ) = 0
  · rw [show intOne.1 = (1 : ℤ) from rfl, h1] at this
    rw [show ofCar (M := intAlg) (0 : ℤ) = none from ofCar_pt intAlg, pair_none_right,
      mul_one] at this
    rw [h1, mul_zero]
    exact this.symm
  · rw [show intOne.1 = (1 : ℤ) from rfl, ofCar_int _ h1, pair_some, fn_intMul_some] at this
    simpa using this.symm

/-- No homotopy of self-maps of the integers passes through the absolute value. -/
theorem stage_ne_abs (f g : intModule ⟶ intModule)
    (h : LSmashStructure.SAlgebra.Mod.Homotopy intSAlgebra f g) (t : I) :
    ¬ ∀ a : ℤ, fn (M := intAlg) (N := intAlg) (h.homotopy.stage t) a = |a| := fun habs => by
  have e := stage_apply f g h t (-1 : ℤ)
  rw [habs, habs] at e
  norm_num at e

end CellApproxSanity

namespace CoordinateFree.LSmashStructure.SAlgebra

open CategoryTheory Limits

section ELocal

universe u v

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra} [HasCoequalizers 𝕃.Algebra] (E : ComplementaryLemmas.FlatRightMod R)

/-- If every module has a localization at `E`, then the E-local objects of the derived category are
equivalent to the derived category localized at `E`. -/
theorem isEquivalence_eLocalSubcategory
    (h : ∀ M : R.Mod, ∃ (ME : R.Mod) (l : M ⟶ ME), IsELocalization E l) :
    (((eEquivalences E).map (Mod.weakEquivalences R).Q).isLocal.ι ⋙
      ((eEquivalences E).map (Mod.weakEquivalences R).Q).Q :
        ELocalSubcategory E ⥤ ELocalDerivedCategory E).IsEquivalence := by
  let W := (eEquivalences E).map (Mod.weakEquivalences R).Q
  suffices h : ∀ X, ∃ (X' : _) (l : X ⟶ X'), W l ∧ W.isLocal X' from
    (ComplementaryLemmas.isEquivalence_ι_isLocal_comp W W.Q h : (W.isLocal.ι ⋙ W.Q).IsEquivalence)
  intro X
  let i := (Mod.weakEquivalences R).Q.objObjPreimageIso X
  obtain ⟨ME, l, hl⟩ := h ((Mod.weakEquivalences R).Q.objPreimage X)
  exact ⟨_, i.inv ≫ (Mod.weakEquivalences R).Q.map l, (MorphismProperty.arrow_mk_iso_iff _
    (Arrow.isoMk i (Iso.refl _) ((Iso.hom_inv_id_assoc i _).trans (Category.comp_id _).symm))).1
      (MorphismProperty.map_mem_map _ _ _ hl.1), hl.2⟩

/-- The E-local subcategory and the derived category localized at `E` are equivalent if every module
has a localization at `E`. -/
theorem nonempty_eLocalEquivalence
    (h : ∀ M : R.Mod, ∃ (ME : R.Mod) (l : M ⟶ ME), IsELocalization E l) :
    Nonempty (ELocalSubcategory E ≌ ELocalDerivedCategory E) :=
  ⟨@Functor.asEquivalence _ _ _ _ _ (isEquivalence_eLocalSubcategory E h)⟩

/-- The functor from modules to the derived category localized at `E`. -/
def toELocalDerivedCategory : R.Mod ⥤ ELocalDerivedCategory E :=
  (Mod.weakEquivalences R).Q ⋙ ((eEquivalences E).map (Mod.weakEquivalences R).Q).Q

/-- E-equivalences are inverted in the derived category localized at `E`. -/
theorem isIso_toELocalDerivedCategory_map {M N : R.Mod} {f : M ⟶ N} (hf : eEquivalences E f) :
    IsIso ((toELocalDerivedCategory E).map f) :=
  MorphismProperty.Q_inverts _ _ (MorphismProperty.map_mem_map _ _ _ hf)

/-- In the derived category localized at `E`, every E-acyclic module is isomorphic to each E-acyclic
terminal module. -/
theorem nonempty_iso_of_isEAcyclic {Z : R.Mod} (hZt : IsTerminal Z) (hZ : IsEAcyclic E Z)
    {W : R.Mod} (hW : IsEAcyclic E W) :
    Nonempty ((toELocalDerivedCategory E).obj W ≅ (toELocalDerivedCategory E).obj Z) :=
  have := isIso_toELocalDerivedCategory_map E (eEquivalences_of_isEAcyclic E (hZt.from W) hW hZ)
  ⟨asIso ((toELocalDerivedCategory E).map (hZt.from W))⟩

/-- For `E = R` the E-equivalences are isomorphisms in the derived category. -/
theorem map_eEquivalences_self_le :
    (eEquivalences (.self R)).map (Mod.weakEquivalences R).Q ≤ MorphismProperty.isomorphisms _ := by
  rw [eEquivalences_self, MorphismProperty.map_le_iff]
  exact (Mod.weakEquivalences R).Q_inverts

/-- For `E = R` nothing more is inverted: the derived category localized at `R` is the derived
category. -/
theorem isEquivalence_Q_self :
    (((eEquivalences (.self R)).map (Mod.weakEquivalences R).Q).Q :
      (Mod.weakEquivalences R).Localization ⥤ ELocalDerivedCategory (.self R)).IsEquivalence :=
  have := Functor.IsLocalization.for_id _ (map_eEquivalences_self_le (R := R))
  Functor.isEquivalence_of_iso (Localization.compUniqFunctor (𝟭 _) (MorphismProperty.Q _)
    ((eEquivalences (.self R)).map (Mod.weakEquivalences R).Q))

/-- For `E = R` every object of the derived category is E-local. -/
theorem isLocal_eEquivalences_self (X : (Mod.weakEquivalences R).Localization) :
    ((eEquivalences (.self R)).map (Mod.weakEquivalences R).Q).isLocal X := fun _ _ f hf =>
  have : IsIso f := map_eEquivalences_self_le f hf
  (asIso f).homFromEquiv.symm.bijective

/-- Maps into an object of the E-local subcategory extend uniquely along E-equivalences. -/
theorem existsUnique_extension (X : ELocalSubcategory E) {M N : R.Mod} {f : M ⟶ N}
    (hf : eEquivalences E f) (g : (Mod.weakEquivalences R).Q.obj M ⟶ X.obj) :
    ∃! h : (Mod.weakEquivalences R).Q.obj N ⟶ X.obj, (Mod.weakEquivalences R).Q.map f ≫ h = g :=
  (Function.bijective_iff_existsUnique _).1 (X.property _ (MorphismProperty.map_mem_map _ _ _ hf)) g

end ELocal

section Idempotent

open ComplementaryLemmas.SeparateSmash

variable {A : Type} [MonoidWithZero A] [TopologicalSpace A] [DiscreteTopology A] {e : A}
  (he : e * e = e) (hc : ∀ a, a * e = e * a)

/-- **Example.** For a central idempotent `e` of a discrete monoid with zero `A`, localizations at
`Ae` exist, so the two categories are equivalent. -/
theorem nonempty_eLocalEquivalence_idemFlat :
    Nonempty (ELocalSubcategory (idemFlat he hc) ≌ ELocalDerivedCategory (idemFlat he hc)) :=
  nonempty_eLocalEquivalence _ fun M => ⟨_, _, isELocalization_toFixed he hc M⟩

/-- If `e ≠ 1`, the module `A` lies outside the local subcategory for `Ae`, up to isomorphism. -/
theorem isEmpty_iso_selfRModule (h1 : e ≠ 1) (X : ELocalSubcategory (idemFlat he hc)) :
    IsEmpty (X.obj ≅ (Mod.weakEquivalences (alg A)).Q.obj (separateSmash.selfRModule (alg A))) :=
  ⟨fun i => not_isELocal_selfRModule he hc h1
    (((eEquivalences _).map (Mod.weakEquivalences _).Q).isLocal.prop_of_iso i X.property)⟩

end Idempotent

end CoordinateFree.LSmashStructure.SAlgebra

end
