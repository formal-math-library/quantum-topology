import Canon.Lemmas.DerivedGeometry.CotangentSpace.FamiliesMaps
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ModuleWeakEquivalences

/-!
# Maps out of a complex to simplicial modules

The maps from a complex to the normalised chains of simplicial modules form an additive functor.
Normalised chains turn Moore equivalences into quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.mapsGroups L`: the simplicial groups of maps.
* `DerivedGeometry.isPullback_of_split`: split exact sequences of simplicial groups.
* `DerivedGeometry.quasiIso_of_isMooreEquivalence`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet LanglandsSpectral EnrichedDGCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

section Split

variable {A E B : SimplicialObject AddCommGrpCat.{u}} {a : A ⟶ E} {b : E ⟶ B} {r : E ⟶ A}
  {s : B ⟶ E}

/-- A split surjection of simplicial groups is a fibration. -/
theorem fibration_of_section (h : s ≫ b = 𝟙 B) : Fibration (underlyingSetMap b) := by
  refine fibration_addCommGrp b fun n v x hx => ⟨s.app _ x, fun j hj => ?_, ?_⟩
  · rw [← app_δ_apply, hx j hj, map_zero]
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n + 1⦌)) x

/-- The first term of a split exact sequence of simplicial groups is the fibre at zero. -/
theorem isPullback_of_split (h₁ : a ≫ r = 𝟙 A) (h₂ : a ≫ b = 0) (h₃ : r ≫ a + b ≫ s = 𝟙 E) :
    IsPullback (underlyingSetMap a) (stdSimplex.isTerminalObj₀.from _) (underlyingSetMap b)
      (SSet.const (X := Δ[0]) (show (B ⋙ forget AddCommGrpCat.{u} : SSet.{u}) _⦋0⦌ from
        (0 : B _⦋0⦌))) := by
  have hr : ∀ {n} (x : A.obj n), r.app n (a.app n x) = x := fun {n} x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
  have hb : ∀ {n} (x : A.obj n), b.app n (a.app n x) = 0 := fun {n} x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) x
  have hs : ∀ {n} (x : E.obj n), a.app n (r.app n x) + s.app n (b.app n x) = x := fun {n} x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h₃ n) x
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun x y ⟨h, _⟩ => ?_, fun x y hxy => ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun x => (hb x).trans (map_zero (B.map _).hom).symm
  · exact (hr x).symm.trans ((congrArg (r.app n) h).trans (hr y))
  · have h₀ : b.app n x = 0 := hxy.trans (map_zero (B.map _).hom)
    refine ⟨r.app n x, ?_, (SSet.stdSimplex.objEquiv (m := n)).injective
      (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
    have h := hs x
    rw [h₀, map_zero, add_zero] at h
    exact h

end Split

section Modules

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

open AlgebraicTopology
open AlgebraicTopology.NormalizedMooreComplex (objX)

/-- Normalised chains are additive. -/
instance additive_normalizedMooreComplex : (normalizedMooreComplex (ModuleCat.{u} K)).Additive where
  map_add {M M' f g} := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    refine (cancel_mono (objX M' n).arrow).1 ((arrow_normalizedMooreComplex_map _ n).trans ?_)
    refine (Preadditive.comp_add _ _ _ _ _ _).trans
      (Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm)
    exact congrArg₂ (· + ·) (arrow_normalizedMooreComplex_map f n).symm
      (arrow_normalizedMooreComplex_map g n).symm

/-- Normalised chains in all degrees are additive. -/
instance additive_normalisedChains : (normalisedChains K).Additive :=
  inferInstanceAs (normalizedMooreComplex (ModuleCat.{u} K) ⋙ natDegrees.extendFunctor _).Additive

/-- **A Moore equivalence is a quasi-isomorphism on normalised chains.** -/
theorem quasiIso_of_isMooreEquivalence {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M')
    (hf : IsMooreEquivalence (Functor.whiskerRight f (forget₂ (ModuleCat.{u} K) AddCommGrpCat) :
      moduleGroups M ⟶ moduleGroups M')) : QuasiIso ((normalisedChains K).map f) := by
  have hi : ∀ {M : SimplicialObject (ModuleCat.{u} K)} n,
      Function.Injective (objX M n).arrow.hom := fun n =>
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hm : ∀ n c, (objX M' n).arrow.hom
      ((((normalizedMooreComplex (ModuleCat.{u} K)).map f).f n).hom c) =
        f.app (op ⦋n⦌) ((objX M n).arrow.hom c) := fun n c =>
    congr($(arrow_normalizedMooreComplex_map f n) c)
  have hn : ∀ {M : SimplicialObject (ModuleCat.{u} K)} {n} {c},
      IsMooreNull (A := moduleGroups M) ((objX M n).arrow.hom c) →
        ∃ y, c = (((normalizedMooreComplex (ModuleCat.{u} K)).obj M).d (n + 1) n).hom y :=
    fun {M n c} ⟨w, hw₀, hw⟩ => by
      obtain ⟨z, rfl⟩ := exists_objX_arrow_eq M n w fun i => hw i.succ (Fin.succ_ne_zero i)
      exact ⟨z, hi n (hw₀.symm.trans (congr($(arrow_normalizedMooreComplex_d M n) z)).symm)⟩
  refine (HomologicalComplex.quasiIso_extendMap_iff _ natDegrees).2 ⟨fun n =>
    (HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n + 1) n _ (ChainComplex.prev ℕ n) rfl).2
      ⟨fun z hz => ?_, fun x w hx hw => hn (hf.injective _ (hasNoFaces_arrow M x hx) ?_)⟩⟩
  · obtain ⟨a, ha, hnull⟩ := hf.surjective _ (hasNoFaces_arrow M' z hz)
    obtain ⟨c, hc, rfl⟩ := exists_cycle_arrow_eq M ha
    obtain ⟨w, hw⟩ := hn (c := z - (((normalizedMooreComplex (ModuleCat.{u} K)).map f).f n).hom c)
      ((congrArg (IsMooreNull (A := moduleGroups M')) ((map_sub (objX M' n).arrow.hom _ _).trans
        (congrArg (_ - ·) (hm n c)))).mpr hnull)
    exact ⟨c, w, hc, (sub_eq_iff_eq_add'.1 hw)⟩
  · refine (congrArg (IsMooreNull (A := moduleGroups M')) ?_).mp (isMooreNull_arrow_d M' w)
    exact (congrArg (objX M' n).arrow.hom hw.symm).trans (hm n x)

end Modules

section Maps

open CochainComplex.HomComplex FurtherNotions

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} (L : ChainComplex (ModuleCat.{u} K) ℤ)

/-- Composition with chain maps is additive. -/
theorem postCycle_add {E E' : ChainComplex (ModuleCat.{u} K) ℤ} (φ ψ : E ⟶ E') (m : ℤ)
    (x : (hom (k := ℤ) L E).X m) :
    ((postCycle L ((chainMapCycles _).map (φ + ψ))).f m).hom x =
      ((postCycle L ((chainMapCycles _).map φ)).f m).hom x +
        ((postCycle L ((chainMapCycles _).map ψ)).f m).hom x := by
  refine Cochain.ext _ _ fun p q hpq => (postCycle_chainMapCycles_v _ m x p q hpq).trans ?_
  exact (Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·)
    (postCycle_chainMapCycles_v φ m x p q hpq) (postCycle_chainMapCycles_v ψ m x p q hpq)).symm

/-- The simplicial groups of maps out of a complex to simplicial modules. -/
def mapsGroups : SimplicialObject (ModuleCat.{u} K) ⥤ SimplicialObject AddCommGrpCat.{u + 1} :=
  chainCycles K ⋙ homFunctor L ⋙ chainFamilies ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u}

instance additive_mapsGroups : (mapsGroups L).Additive where
  map_add {M M' f g} := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ULift.ext _ _
      (Subtype.ext (funext fun m => funext fun s => ?_)))
    refine Eq.trans ?_
      (postCycle_add L ((normalisedChains K).map f) ((normalisedChains K).map g) _ _)
    exact congrArg (fun φ => ((postCycle L ((chainMapCycles _).map φ)).f m).hom _)
      (normalisedChains K).map_add

end Maps

end DerivedGeometry

end
