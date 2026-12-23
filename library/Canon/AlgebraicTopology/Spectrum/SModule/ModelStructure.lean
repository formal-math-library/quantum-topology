import Canon.AlgebraicTopology.Spectrum.SModule.TorExt
import Canon.AlgebraicTopology.Spectrum.SModule.Bousfield
import Canon.AlgebraicTopology.Operad.Basic
import Canon.AlgebraicTopology.Operad.Endomorphism


universe u v

open CategoryTheory Limits

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]


variable {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

def LSmashStructure.SModule.Homotopy.stage {M N : L.SModule} {f g : M ⟶ N}
    (h : SModule.Homotopy L f g) (t : unitInterval) : M.obj ⟶ N.obj :=
  ⟨ObjectProperty.homMk (h.toTensorHom.slice t), h.slice_comm t⟩

namespace LSmashStructure.SAlgebra

variable (R : L.SAlgebra)

structure Mod.Homotopy {M N : R.Mod} (f g : M ⟶ N) where
  homotopy : SModule.Homotopy L ((Mod.forget R).map f) ((Mod.forget R).map g)
  stage_comm : ∀ t, (L.smash.obj R.carrier.obj).map (homotopy.stage t) ≫ N.obj.act =
    M.obj.act ≫ homotopy.stage t

/-- A *cell approximation* `Γ` of `R`-modules: for every `M` a cell `R`-module `ΓM` with a weak
equivalence `γ_M : ΓM → M`, and for every map `f : M → N` a map `Γf : ΓM → ΓN` with
`γ_N ∘ Γf` homotopic to `f ∘ γ_M`.

See more: standard textbooks
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.70.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §6, after eq.
(5); Theorem 1.5 (Γ, γ natural up to homotopy)
Convention: the choices `ΓM`, `γ_M`, `Γf` are data; that `Γf` is unique up to homotopy is recorded in `WhiteheadCellApproxFunctor`. -/
structure CellApproxFunctor where
  /-- The cell approximation of a module: a module `ΓM` that is a cell `R`-module in the sense of
  `IsCellRModule`, with its weak equivalence to `M`. -/
  approx : ∀ M : R.Mod, CellApprox R M
  /-- The map `Γf`. -/
  map : ∀ {M N : R.Mod}, (M ⟶ N) → ((approx M).obj ⟶ (approx N).obj)
  map_comm : ∀ {M N : R.Mod} (f : M ⟶ N),
    Nonempty (Mod.Homotopy R (map f ≫ (approx N).hom) ((approx M).hom ≫ f))

/-- The cell approximation functor: a cell approximation in which `Γf` is determined up to homotopy
by the square, as the Whitehead theorem for cell modules yields; so `f ↦ [Γf]` is well defined.

See more: standard textbooks
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.70.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §6, after eq.
(5); Theorem 1.5 (Γ, γ natural up to homotopy)
Convention: uniqueness up to homotopy is a field, so no Whitehead theorem is assumed of any class of modules. -/
structure WhiteheadCellApproxFunctor extends CellApproxFunctor R where
  map_unique : ∀ {M N : R.Mod} (f : M ⟶ N) (g : (approx M).obj ⟶ (approx N).obj),
    Nonempty (Mod.Homotopy R (g ≫ (approx N).hom) ((approx M).hom ≫ f)) →
      Nonempty (Mod.Homotopy R g (map f))

def IsHom {A B : L.SAlgebra} (g : A.carrier.obj ⟶ B.carrier.obj) : Prop :=
  A.unit ≫ g = B.unit ∧
    A.mul ≫ g = (L.smash.map g).app A.carrier.obj ≫ (L.smash.obj B.carrier.obj).map g ≫ B.mul

variable {R} [HasCoequalizers 𝕃.Algebra] (E : ComplementaryLemmas.FlatRightMod R)

/-- The derived category of `R`-modules localised at `E`: the derived category of `R`-modules with
the classes of the E-equivalences inverted. Here `E ∧_R −` keeps weak equivalences, as it does for
the cell modules `E` of the source (Elmendorf–Kriz–Mandell–May, VIII.1, pages 155 and 156). -/
def ELocalDerivedCategory := ((eEquivalences E).map (Mod.weakEquivalences R).Q).Localization

instance : Category (ELocalDerivedCategory E) :=
  inferInstanceAs (Category ((eEquivalences E).map (Mod.weakEquivalences R).Q).Localization)

/-- The full subcategory of the derived category of `R`-modules on the E-local objects: those into
which every E-equivalence induces a bijection on maps. Here `E ∧_R −` keeps weak equivalences, as
it does for the cell modules `E` of the source (Elmendorf–Kriz–Mandell–May, VIII.1). -/
def ELocalSubcategory :=
  ((eEquivalences E).map (Mod.weakEquivalences R).Q).isLocal.FullSubcategory

instance : Category (ELocalSubcategory E) := inferInstanceAs
  (Category ((eEquivalences E).map (Mod.weakEquivalences R).Q).isLocal.FullSubcategory)

end LSmashStructure.SAlgebra

structure LSmashStructure.FreeSAlgebra (P : L.SAlgebra → Prop) (M : 𝕃.Algebra)
    (hM : L.IsSModule M) where
  alg : L.SAlgebra
  prop : P alg
  ι : M ⟶ alg.carrier.obj
  lift : ∀ A : L.SAlgebra, P A → (M ⟶ A.carrier.obj) → (alg.carrier.obj ⟶ A.carrier.obj)
  lift_isHom : ∀ A hA f, SAlgebra.IsHom (lift A hA f)
  ι_lift : ∀ A hA f, ι ≫ lift A hA f = f
  lift_unique : ∀ A hA f (g : alg.carrier.obj ⟶ A.carrier.obj), SAlgebra.IsHom g → ι ≫ g = f →
    g = lift A hA f


theorem LSmashStructure.isSModule_freeSModule_of_isSModule_sphere (hS : L.IsSModule L.sphere)
    (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) : L.IsSModule (L.freeSModule X) := by
  have : IsIso (L.unitMap.app L.sphere) := hS
  have e : L.unitMap.app ((L.smash.obj L.sphere).obj (𝕃.free.obj X)) =
      inv (L.assoc L.sphere L.sphere (𝕃.free.obj X)).hom ≫
        (L.smash.map (L.unitMap.app L.sphere)).app (𝕃.free.obj X) := by
    rw [← L.unitMap_assoc L.sphere (𝕃.free.obj X), IsIso.inv_hom_id_assoc]
  show IsIso (L.unitMap.app ((L.smash.obj L.sphere).obj (𝕃.free.obj X)))
  rw [e]
  infer_instance

end CoordinateFree

namespace Operad

variable (K : Type u) [TopologicalSpace K] [LocallyCompactSpace K] (B : UnreducedOperad.{u})

def mappingOperad : UnreducedOperad.{u} where
  ops n := C(K, B.ops n)
  one := .const K B.one
  relabel e f := (⟨B.relabel e, B.continuous_relabel e⟩ : C(_, _)).comp f
  comp js f g := ⟨fun t => B.comp js (f t) fun i => g i t, (B.continuous_comp js).comp
    ((map_continuous f).prodMk (continuous_pi fun i => map_continuous (g i)))⟩
  continuous_relabel _ := ContinuousMap.continuous_postcomp _
  continuous_comp js := ContinuousMap.continuous_of_continuous_uncurry _ <|
    (B.continuous_comp js).comp ((continuous_fst.fst.eval continuous_snd).prodMk
      (continuous_pi fun i => ((continuous_apply i).comp continuous_fst.snd).eval continuous_snd))
  relabel_refl c := ContinuousMap.ext fun t => B.relabel_refl (c t)
  relabel_trans e f c := ContinuousMap.ext fun t => B.relabel_trans e f (c t)
  one_comp c := ContinuousMap.ext fun t => B.one_comp (c t)
  comp_one c := ContinuousMap.ext fun t => B.comp_one (c t)
  comp_assoc js ls c _ _ := ContinuousMap.ext fun t => B.comp_assoc js ls (c t) _ _
  comp_relabel_left e js c _ := ContinuousMap.ext fun t => B.comp_relabel_left e js (c t) _
  comp_relabel_right js js' τ c _ :=
    ContinuousMap.ext fun t => B.comp_relabel_right js js' τ (c t) _

variable {B} {D : UnreducedOperad.{u}} (ψ : UnreducedOperad.Hom B D)

def powered : UnreducedOperad.{u} where
  ops n := {p : D.ops n × C(K, B.ops n) // ∀ t, ψ.app n (p.2 t) = p.1}
  top _ := instTopologicalSpaceSubtype
  one := ⟨(D.one, .const K B.one), fun _ => ψ.map_one⟩
  relabel e p := ⟨(D.relabel e p.1.1, (ContinuousMap.mk _ (B.continuous_relabel e)).comp p.1.2),
    fun t => (ψ.map_relabel e _).trans (congrArg _ (p.2 t))⟩
  comp js c d := ⟨(D.comp js c.1.1 fun i => (d i).1.1, (mappingOperad K B).comp js c.1.2 fun i => (d i).1.2),
    fun t => (ψ.map_comp js _ _).trans (congrArg₂ (D.comp js) (c.2 t) (funext fun i => (d i).2 t))⟩
  continuous_relabel e := by
    refine .subtype_mk (.prodMk ?_ ?_) _
    · exact (D.continuous_relabel e).comp (continuous_fst.comp continuous_induced_dom)
    · exact (ContinuousMap.continuous_postcomp _).comp (continuous_snd.comp continuous_induced_dom)
  continuous_comp js := by
    have hM : Continuous fun p : C(K, B.ops _) × (∀ i, C(K, B.ops (js i))) =>
        (mappingOperad K B).comp js p.1 p.2 := (mappingOperad K B).continuous_comp js
    refine .subtype_mk (.prodMk ((D.continuous_comp js).comp (.prodMk ?_ (continuous_pi fun i =>
      ?_))) (hM.comp (.prodMk ?_ (continuous_pi fun i => ?_)))) _
    exacts [continuous_fst.comp (continuous_induced_dom.comp continuous_fst),
      continuous_fst.comp (continuous_induced_dom.comp ((continuous_apply i).comp continuous_snd)),
      continuous_snd.comp (continuous_induced_dom.comp continuous_fst),
      continuous_snd.comp (continuous_induced_dom.comp ((continuous_apply i).comp continuous_snd))]
  relabel_refl _ := Subtype.ext (Prod.ext (D.relabel_refl _) ((mappingOperad K B).relabel_refl _))
  relabel_trans e f _ := Subtype.ext (Prod.ext (D.relabel_trans e f _) ((mappingOperad K B).relabel_trans e f _))
  one_comp _ := Subtype.ext (Prod.ext (D.one_comp _) ((mappingOperad K B).one_comp _))
  comp_one _ := Subtype.ext (Prod.ext (D.comp_one _) ((mappingOperad K B).comp_one _))
  comp_assoc js ls _ _ _ := Subtype.ext (Prod.ext (D.comp_assoc ..) ((mappingOperad K B).comp_assoc ..))
  comp_relabel_left e js _ _ :=
    Subtype.ext (Prod.ext (D.comp_relabel_left ..) ((mappingOperad K B).comp_relabel_left ..))
  comp_relabel_right js js' τ _ _ :=
    Subtype.ext (Prod.ext (D.comp_relabel_right ..) ((mappingOperad K B).comp_relabel_right ..))

def powered.proj : UnreducedOperad.Hom (powered K ψ) D :=
  ⟨fun _ => ⟨fun p => p.1.1, continuous_fst.comp continuous_induced_dom⟩, rfl, fun _ _ => rfl,
    fun _ _ _ => rfl⟩

def powered.toMappingOperad : UnreducedOperad.Hom (powered K ψ) (mappingOperad K B) :=
  ⟨fun _ => ⟨fun p => p.1.2, continuous_snd.comp continuous_induced_dom⟩, rfl, fun _ _ => rfl,
    fun _ _ _ => rfl⟩

end Operad
