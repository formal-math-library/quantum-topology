import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsQuasicategory
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsSections
import Canon.Lemmas.DerivedGeometry.SupportConditions.SupportedFamily
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.EquivalencePreimage

/-!
# Coherent sheaves with prescribed support as sections

For a conical support condition compatible with smooth maps, and when sheaves descend along the
affines smooth over the prestack, the coherent sheaves with that support are the coCartesian
sections of the family of supported coherent modules over these affines.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 8.2.

## Main results

* `DerivedGeometry.Prestack.exists_isEquivalence_supportedCoherent_sections`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)

noncomputable section

namespace InfinityCat

variable {X B K T : SSet.{u}} {q : X ⟶ B}

/-- Over a simplicial subset of the base, the coCartesian sections of a full subfamily closed under
pushforward are those of the family with values in it. -/
theorem exists_iso_coCartesianSections_preimage_inf (hq : IsCoCartesianFibration q)
    (A : B.Subcomplex) [Quasicategory (A : SSet.{u})] (P : Set (X _⦋0⦌))
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → q.app _ e ∈ A.obj (op ⦋1⦌) →
      X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    {r : ((A.preimage q ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ⟶
      (A : SSet.{u})}
    (hr : r ≫ A.ι = (A.preimage q ⊓ InfinityCat.fullSubcomplex X P).ι ≫ q)
    (g : K ⊗ T ⟶ (A : SSet.{u})) :
    ∃ ψ : (coCartesianSections r g : SSet.{u}) ≅
        (InfinityCat.fullSubcomplex (coCartesianSections (A.fromPreimage q) g : SSet.{u})
          (sectionsWithValues (A.fromPreimage q) g {x | x.1 ∈ P}) : SSet.{u}),
      ψ.hom ≫ (InfinityCat.fullSubcomplex _ _).ι ≫ (coCartesianSections _ g).ι =
        (coCartesianSections r g).ι ≫ (ihom K).map (Subcomplex.homOfLE inf_le_left) ▷ T := by
  obtain ⟨θ, hθι, hθ⟩ := exists_iso_preimage_inf_fullSubcomplex hr
  have hqA := hq.of_isPullback (LeftLocalization.isPullback_fromPreimage q A)
  have hP' := isPushforwardClosed_fromPreimage hq A P hP
  have h₁ := exists_isIso_coCartesianSections_of_isPullback
    (IsPullback.of_horiz_isIso ⟨hθ.trans (Category.comp_id r).symm⟩)
    (isCoCartesianFibration_fullSubfamily hqA hP') g
  rw [Category.comp_id] at h₁
  obtain ⟨ψ₁, hψ₁, e₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂, e₂⟩ := exists_isIso_coCartesianSections_fullSubfamily (g := g) hqA hP'
  refine ⟨asIso (ψ₁ ≫ ψ₂), ?_⟩
  rw [asIso_hom, Category.assoc, e₂, ← Category.assoc, e₁, Category.assoc, ← comp_whiskerRight,
    ← Functor.map_comp, hθι]

/-- A set of vertices closed under pushforward is closed under equivalence. -/
theorem IsPushforwardClosed.mem_of_isInvertibleEdge [Quasicategory X] [Quasicategory B]
    [InnerFibration q] {P : Set (X _⦋0⦌)} (hP : IsPushforwardClosed q P) {x y : X _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge e) (hy : y ∈ P) : x ∈ P := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact Set.mem_of_eq_of_mem I.inv.tgt_eq.symm (hP I.inv.edge (isCoCartesianEdge_of_invStruct q
    (SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := I.inv) rfl
      ⟨⟨e, I.invHomId, I.homInvId⟩⟩)) (Set.mem_of_eq_of_mem I.inv.src_eq hy))

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k) (N : SupportCondition Y)

/-- **Coherent sheaves with prescribed support are the coCartesian sections of the family of
supported coherent modules** over the affines smooth over the prestack: a sheaf goes to the family
of its restrictions. -/
theorem exists_isEquivalence_supportedCoherent_sections (hN : IsConicalSupportCondition Y N)
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ))
    (hd : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (smoothPoints Y).ι) :
    ∃ E : (supportedCoherent Y N : SSet.{u + 1}) ⟶
        (coCartesianSections (supportedModulesProj Y N)
          (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (coCartesianSections _ _).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction Y N) := by
  have hq := (isCoCartesianFibration_moduleFamilyProj k).of_isPullback
    (isPullback_modulesOverPoints Y)
  have : Quasicategory (smoothPoints Y : SSet.{u + 1}) := quasicategory_smoothPoints Y
  obtain ⟨E₀, hE₀, hEv⟩ := exists_isEquivalence_qcoh_sections Y hd
  let q := (smoothPoints Y).fromPreimage (modulesOverPoints.proj Y)
  let g := fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})
  have := (hq.of_isPullback (LeftLocalization.isPullback_fromPreimage _ (smoothPoints Y))).1
  have := quasicategory_of_innerFibration q
  have := hE₀.2.1
  let P : Set ((modulesOverPoints Y : SSet.{u + 1}) _⦋0⦌) := {z | ∃ hz :
    (modulesOverPoints.proj Y).app _ z ∈ (smoothPoints Y).obj (op ⦋0⦌),
      IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ ⟨_, hz⟩)) (N ⟨_, hz⟩)
        ((modulesOverPoints.module Y).app _ z)}
  have hP : ∀ e : (modulesOverPoints Y : SSet.{u + 1}) _⦋1⦌,
      IsCoCartesianEdge (modulesOverPoints.proj Y) e →
        (modulesOverPoints.proj Y).app _ e ∈ (smoothPoints Y).obj (op ⦋1⦌) →
          (modulesOverPoints Y : SSet.{u + 1}).δ 1 e ∈ P →
            (modulesOverPoints Y : SSet.{u + 1}).δ 0 e ∈ P :=
    fun e he hfe hs => isCoherentWithSupport_δ_zero_of_mem hN hnoeth hfin hrel he hfe hs
  obtain ⟨ψ, hψ⟩ := exists_iso_coCartesianSections_preimage_inf hq (smoothPoints Y) P hP
    (r := supportedModulesProj Y N) (Subcomplex.lift_ι _ _) g
  have hmem : {F | ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y)
        (sectionValue Y F y.1)} = E₀.app _ ⁻¹' sectionsWithValues q g {x | x.1 ∈ P} := by
    have key : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
        (z : (modulesOverPoints Y : SSet.{u + 1}) _⦋0⦌) (v : (moduleFamily k) _⦋0⦌),
        (modulesOverPoints.proj Y).app _ z = y.1 → (modulesOverPoints.module Y).app _ z = v →
          (IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y) v ↔
            z ∈ P) := by
      rintro ⟨_, hy⟩ z _ rfl rfl
      exact ⟨fun h => ⟨hy, h⟩, fun ⟨_, h⟩ => h⟩
    refine Set.ext fun F => forall_congr' fun y => key y _ _ ?_ ?_
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (coCartesianSectionsEval_comp q g y) _) (E₀.app _ F)
      exact (congrArg Subtype.val h).trans (congrArg Subtype.val (const_app_zero y (E₀.app _ F)))
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hEv (op ⦋0⦌))
        ((y, F) : ((smoothPoints Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌)
      rw [coCartesianSectionsEval_app, const_app_zero]
      exact h
  have hclosed : ∀ (a b : (coCartesianSections q g : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge a b),
      IsInvertibleEdge e → b ∈ sectionsWithValues q g {x | x.1 ∈ P} →
        a ∈ sectionsWithValues q g {x | x.1 ∈ P} := fun a b e he hb y =>
    (isPushforwardClosed_fromPreimage hq (smoothPoints Y) P hP).mem_of_isInvertibleEdge
      (e.map (coCartesianSectionsEval q g y)) (he.map _) (hb y)
  have hE := hE₀.fullMap hmem hclosed
  have := quasicategory_of_iso ψ.symm
  refine ⟨_ ≫ ψ.inv, hE.comp (isEquivalence_of_isIso_map ψ.inv), ?_⟩
  let j : (supportedModules Y N : SSet.{u + 1}) ⟶
    ((smoothPoints Y).preimage (modulesOverPoints.proj Y) : SSet.{u + 1}) :=
      Subcomplex.homOfLE inf_le_left
  have : Mono j := mono_of_mono_fac (show j ≫ Subcomplex.ι _ = (supportedModules Y N).ι from rfl)
  have h := congrArg (fun t => ψ.inv ≫ t ≫ fst _ _) hψ
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerRight_fst] at h
  rw [← cancel_mono ((ihom (smoothPoints Y : SSet.{u + 1})).map j),
    ← MonoidalClosed.curry_natural_right, ← supportedCoherent_ι_comp_sections Y N hEv]
  exact (congrArg (InfinityCat.fullMap E₀ _ ≫ ·) h).symm

end DerivedGeometry.Prestack

end
