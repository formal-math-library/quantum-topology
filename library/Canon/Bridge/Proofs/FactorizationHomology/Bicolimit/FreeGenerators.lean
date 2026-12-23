/-
Linear presheaves as free cocompletions, for bicolimits.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Generators
import Canon.Lemmas.CategoryTheory.Linear.LinearPresheafPresentable

/-!
# The representable presheaves as generators

The nerve of the representable linear presheaves on a small linear category is the inclusion of
linear presheaves among all presheaves of modules.  Hence linear presheaves satisfy the
hypotheses which `isBicolimit_of_generators` makes on the generators: the nerve is fully faithful,
and every linear functor on the small category extends to a cocontinuous linear one.

## Main results

* `full_linearNerve_yonedaModule`, `faithful_linearNerve_yonedaModule`
* `exists_extension_yonedaModule`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace FactorizationHomology.Bridge

universe w u

variable (k : Type w) [CommRing k] (A : Type w) [SmallCategory A] [Preadditive A] [Linear k A]

/-- The nerve of the representable presheaves is the inclusion of linear presheaves. -/
def linearNerveYonedaIso :
    Canon.linearNerve k (Linear.yonedaModule k A) ≅ (Linear.IsLinearPresheaf k A).ι :=
  NatIso.ofComponents
    (fun P => NatIso.ofComponents (fun a => (Linear.yonedaModuleHomIso k a.unop).app P)
      fun {a b} f => ModuleCat.hom_ext (LinearMap.ext
        fun φ : (Linear.yonedaModule k A).obj a.unop ⟶ P => by
          have h := congr($(φ.hom.naturality f).hom (𝟙 a.unop))
          refine Eq.trans ?_ h
          exact congrArg (φ.hom.app b).hom
            ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm)))
    fun {P Q} g => by
      ext a φ
      rfl

theorem full_linearNerve_yonedaModule :
    (Canon.linearNerve k (Linear.yonedaModule k A)).Full :=
  Functor.Full.of_iso (linearNerveYonedaIso k A).symm

theorem faithful_linearNerve_yonedaModule :
    (Canon.linearNerve k (Linear.yonedaModule k A)).Faithful :=
  Functor.Faithful.of_iso (linearNerveYonedaIso k A).symm

/-- A linear functor to a cocomplete linear category extends to linear presheaves by a
cocontinuous linear functor. -/
theorem exists_extension_yonedaModule {L : Type u} [Category.{w} L] [Preadditive L] [Linear k L]
    [HasColimitsOfSize.{w, w} L] (Φ : A ⥤ L) [Φ.Additive] [Φ.Linear k] :
    ∃ T : Linear.LeftModule k A ⥤ L, Canon.IsCocontinuousLinear k T ∧
      Nonempty (Linear.yonedaModule k A ⋙ T ≅ Φ) := by
  have := full_linearNerve_yonedaModule k A
  have := faithful_linearNerve_yonedaModule k A
  obtain ⟨T, hT, -, e⟩ := Canon.exists_linearExtension (k := k)
    (y := Linear.yonedaModule k A) Φ fun l =>
      ⟨⟨(Canon.linearNerve k Φ).obj l, fun X Y r f g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun u : Φ.obj Y ⟶ l => ?_)
        change Φ.map (r • f + g) ≫ u = r • (Φ.map f ≫ u) + Φ.map g ≫ u
        rw [Φ.map_add, Φ.map_smul, Preadditive.add_comp, Linear.smul_comp]⟩,
        ⟨(linearNerveYonedaIso k A).app _⟩⟩
  exact ⟨T, hT, e⟩

end FactorizationHomology.Bridge

end
