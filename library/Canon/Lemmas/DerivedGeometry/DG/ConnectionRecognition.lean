import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.DerivedGeometry.DG.ConnectionSegal
import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion

/-!
# Recognition of the localisation of tuples of connections

Let a map from the tuples of connections to a symmetric monoidal infinity-category over pointed
finite sets invert the quasi-isomorphisms and send strongly coCartesian maps to coCartesian edges.
If on tuples of length one it localises the modules with connection onto the underlying
infinity-category, it is a localisation of all tuples: it extends over pointed finite sets along
the symmetric monoidal localisation, and the extension is a symmetric monoidal functor which is an
equivalence of underlying infinity-categories.

## Main results

* `DerivedGeometry.ConnectionTuples.isLocalization_of_isLocalizationAt_underlying`.
* `DerivedGeometry.ConnectionTuples.isLocalization_of_isLocalizationAt_single`: the same with the
  modules with connection as tuples of length one.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.RelativeLocalization CobordismGeneral.Localisation

noncomputable section

namespace DerivedGeometry.ConnectionTuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}
  {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}} {Λ : nerve (ConnectionTuples δ) ⟶ Q}

/-- **Recognition of the localisation of tuples of connections** by the modules with
connection. -/
theorem isLocalization_of_isLocalizationAt_underlying (hq : IsSymmetricMonoidal q)
    (hΛq : Λ ≫ q = toNFin δ) (hinv : ∀ e ∈ quasiIsos δ, Q.IsInvertibleEdge (Λ.app _ e))
    (hcc : ∀ {X Y : ConnectionTuples δ} (φ : X ⟶ Y),
      (positions δ).IsStronglyCocartesian ((positions δ).map φ) φ →
        IsCoCartesianEdge q (Λ.app _ (ComposableArrows.mk₁ φ)))
    {l : nerve (Families δ 1) ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})}
    (hlι : l ≫ (fibre q (NFin.pt 1)).ι = nerveMap (familyTuples δ 1) ≫
      (nerveLiftHomsIso.{u + 1, u, u + 1} (ConnectionTuples δ)).inv ≫ Λ)
    (hl : IsLocalizationAt (nerveEdges (familyQuasiIsos δ 1)) l) :
    IsLocalization Λ (quasiIsos δ) := by
  obtain ⟨E, L, q₀, l₀, hE, hq₀, hLq, hL, hLcc, hl₀ι, hl₀⟩ := exists_symMonLocalization δ
  have := hE
  have hqcc := hq.isCoCartesianFibration
  have := hqcc.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory Q := quasicategory_of_innerFibration q
  have hLAt : IsLocalizationAt (· ∈ quasiIsos δ) L := isLocalizationAt_mem_of_isLocalization hL
  obtain ⟨T, hTq, hover⟩ := exists_extension_over_of_isLocalizationAt hqcc hLAt hinv
    (hLq.trans hΛq.symm)
  have hLTcc : ∀ {X Y : ConnectionTuples δ} (φ : X ⟶ Y),
      (positions δ).IsStronglyCocartesian ((positions δ).map φ) φ →
        IsCoCartesianEdge q ((L ≫ T).app _ (ComposableArrows.mk₁ φ)) := fun φ hφ => by
    obtain ⟨H, h₀, h₁, hH⟩ := hover.areNaturallyEquivalent.symm
    rw [← h₁]
    refine isCoCartesianEdge_app_end hqcc.1 H _ ?_
      (isCoCartesianEdge_component_of_isInvertibleTransformation hqcc hH)
    rw [h₀]
    exact hcc φ hφ
  have hT : IsSymMonFunctor q₀ q T := ⟨hTq, fun e he => by
    refine isCoCartesianEdge_app_of_representatives hq₀.isCoCartesianFibration hqcc.1
      (fun a => ∃ x, a = L.app _ x) (fun y => ?_) ?_ he
    · obtain ⟨x, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt hLAt y
      exact ⟨_, ⟨x, rfl⟩, ⟨i.symm⟩⟩
    · rintro _ ⟨x, rfl⟩ j f
      obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
      have hX : nerveEquiv (q₀.app _ (L.app (op ⦋0⦌) (nerveEquiv.symm X))) = (positions δ).obj X :=
        congrArg (fun G : nerve (ConnectionTuples δ) ⟶ NFin.{u + 1} =>
          nerveEquiv (G.app (op ⦋0⦌) (nerveEquiv.symm X))) hLq
      obtain ⟨Y, φ, hφ⟩ := exists_isStronglyCocartesian X (eqToHom hX.symm ≫ f)
      have := hφ.toIsHomLift
      have hY : (positions δ).obj Y = j :=
        IsHomLift.codomain_eq (positions δ) (eqToHom hX.symm ≫ f) φ
      have hφ' : (positions δ).IsStronglyCocartesian ((positions δ).map φ) φ := by
        subst hY
        rwa [← IsHomLift.eq_of_isHomLift (positions δ) (eqToHom hX.symm ≫ f) φ]
      refine ⟨L.app _ (ComposableArrows.mk₁ φ), ?_, ?_, hLcc φ hφ', hLTcc φ hφ'⟩
      · exact (δ_naturality_apply L 1 _).symm.trans
          (congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
      · have e := congrArg (fun G : nerve (ConnectionTuples δ) ⟶ NFin.{u + 1} =>
          G.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) hLq
        refine e.trans ?_
        refine ComposableArrows.ext₁ hX.symm hY ?_
        refine (IsHomLift.fac' (positions δ) (eqToHom hX.symm ≫ f) φ).trans ?_
        simp only [eqToHom_trans_assoc, Category.assoc]
        rfl⟩
  have hconst : (nerveMap (familyTuples δ 1) ≫
      (nerveLiftHomsIso.{u + 1, u, u + 1} (ConnectionTuples δ)).inv) ≫ toNFin δ =
        SSet.const (NFin.pt.{u + 1} 1) := by
    rw [← hΛq, Category.assoc, ← reassoc_of% hlι, fibre_ι_comp, comp_const]
  let m : nerve (Families δ 1) ⟶ (fibre (toNFin δ) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hconst)
  have hLT : (L ≫ T) ≫ q = toNFin δ :=
    (Category.assoc L T q).trans ((congrArg (L ≫ ·) hTq).trans hLq)
  have hfib : AreNaturallyEquivalent (l₀ ≫ fibreMap T hTq (NFin.pt 1)) l := by
    have h₀ : m ≫ fibreMap (L ≫ T) hLT (NFin.pt 1) = l₀ ≫ fibreMap T hTq (NFin.pt 1) := by
      apply (cancel_mono (fibre q (NFin.pt 1)).ι).1
      refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (Straightening.fibreMap_ι _ _ _)).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L ≫ T)
          (Subcomplex.lift_ι _ _))).trans ?_))
      refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (l₀ ≫ ·)
        (Straightening.fibreMap_ι T hTq _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ T) hl₀ι).trans ?_))))
      simp only [Category.assoc]
    have h₁ : m ≫ fibreMap Λ hΛq (NFin.pt 1) = l := by
      apply (cancel_mono (fibre q (NFin.pt 1)).ι).1
      rw [Category.assoc, Straightening.fibreMap_ι, ← Category.assoc m, Subcomplex.lift_ι, hlι,
        Category.assoc]
    exact h₀ ▸ h₁ ▸ (hover.fibreMap (hF := hLT) (hG := hΛq) (NFin.pt 1)).comp_left m
  have : InnerFibration q₀ := hq₀.isCoCartesianFibration.1
  have := quasicategory_fibre q₀ (NFin.pt.{u + 1} 1)
  have := quasicategory_fibre q (NFin.pt.{u + 1} 1)
  obtain ⟨T₁, hT₁, hlT⟩ := exists_isEquivalence_of_isLocalizationAt hl₀ hl
  have hT₁' : IsEquivalence (fibreMap T hTq (NFin.pt 1)) := hT₁.of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_natEquiv (natEquiv_symm (natEquiv_of_comp hl₀ inferInstance
      (natEquiv_trans (natEquiv_of_areNaturallyEquivalent hfib) (natEquiv_symm hlT)))))
  exact isLocalization_of_isLocalizationAt_mem (isLocalizationAt_of_natEquiv inferInstance
    inferInstance
    (isLocalizationAt_comp_of_isEquivalence hLAt (hT.isEquivalence_of_underlying hq₀ hq hT₁'))
    (natEquiv_of_areNaturallyEquivalent hover.areNaturallyEquivalent))

variable (δ) in
/-- The quasi-isomorphisms of modules with connection. -/
def moduleQuasiIsos : MorphismProperty (ConnectionModule δ) := fun _ _ f =>
  ModuleTuple.IsQuasiIso ((ConnectionModule.single δ).map f).1.1

/-- **Recognition of the localisation of tuples of connections**, read on the modules with
connection as tuples of length one. -/
theorem isLocalization_of_isLocalizationAt_single (hq : IsSymmetricMonoidal q)
    (hΛq : Λ ≫ q = toNFin δ) (hinv : ∀ e ∈ quasiIsos δ, Q.IsInvertibleEdge (Λ.app _ e))
    (hcc : ∀ {X Y : ConnectionTuples δ} (φ : X ⟶ Y),
      (positions δ).IsStronglyCocartesian ((positions δ).map φ) φ →
        IsCoCartesianEdge q (Λ.app _ (ComposableArrows.mk₁ φ)))
    {l : nerve (ConnectionModule δ) ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})}
    (hlι : l ≫ (fibre q (NFin.pt 1)).ι = nerveMap (ConnectionModule.single δ) ≫ Λ)
    (hl : IsLocalizationAt (nerveEdges (moduleQuasiIsos δ)) l) :
    IsLocalization Λ (quasiIsos δ) := by
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have := quasicategory_fibre q (NFin.pt.{u + 1} 1)
  let P : (Fin 1 → ConnectionModule δ) ⥤ ConnectionModule δ := Pi.eval _ 0
  let C : ConnectionModule δ ⥤ (Fin 1 → ConnectionModule δ) := Functor.pi' fun _ => 𝟭 _
  have hPC : P ⋙ C = 𝟭 _ := Functor.pi_ext _ _ fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    rfl
  let T : MorphismProperty (Fin 1 → ConnectionModule δ) := fun _ _ f =>
    ∀ a, moduleQuasiIsos δ (f a)
  have hid : ∀ M, moduleQuasiIsos δ (𝟙 M) := fun M => by
    rw [moduleQuasiIsos, CategoryTheory.Functor.map_id]
    exact isQuasiIso_of_isIso _
  have heq : ∀ {M N : Fin 1 → ConnectionModule δ} (h : M = N), T (eqToHom h) := fun h a => by
    subst h
    exact hid _
  have hP : IsLocalizationAt (nerveEdges T) (nerveMap P ≫ l) :=
    isLocalizationAt_nerveMap_comp_of_deformation hl P C (fun _ _ f hf => hf 0)
      (fun _ _ f hf _ => hf) (eqToHom hPC.symm)
      (fun M => by
        rw [eqToHom_app]
        exact heq _)
      (𝟙 _) (fun M => hid _)
  let e := nerveLiftHomsIso.{u + 1, u, u + 1} (Fin 1 → ConnectionModule δ)
  have hF : IsLocalizationAt (nerveEdges (familyQuasiIsos δ 1)) (e.inv ≫ nerveMap P ≫ l) :=
    isLocalizationAt_iso_comp e.symm (fun _ => Iff.rfl) hP
  refine isLocalization_of_isLocalizationAt_underlying hq hΛq hinv hcc ?_ hF
  have h : P ⋙ ConnectionModule.single δ =
      tupleFunctor δ 1 ⋙ Functor.Fiber.fiberInclusion := by
    calc P ⋙ ConnectionModule.single δ
        = (P ⋙ C) ⋙ tupleFunctor δ 1 ⋙ Functor.Fiber.fiberInclusion := rfl
      _ = _ := by rw [hPC]; rfl
  simp only [Category.assoc, hlι]
  refine congrArg (· ≫ Λ) (congrArg (e.inv ≫ ·) (congrArg nerveMap h)) |>.trans ?_
  rfl

end DerivedGeometry.ConnectionTuples
