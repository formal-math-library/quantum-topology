import Canon.Bridge.Proofs.InfinityCat.FreeSections.AllSectionsStable
import Canon.Bridge.Proofs.InfinityCat.FreeSections.Resolution
import Canon.Lemmas.DerivedGeometry.SupportConditions.SectionCompact
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.Proofs.IndBicocontinuous
import Canon.Lemmas.InfinityCat.Stable.Octahedron
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.InfinityCat.StableSections.ExactValues

/-!
# Compact sections over the semisimplices

Let `p` be a family of stable presentable infinity-categories over the semisimplices and let a
stable infinity-category `C` map fully faithfully to the sections of `p` with colimit preserving values.
An object of `C` is compact when its section is coCartesian with compact values and the maps from
its values to those of every object of `C`, transported along the faces, are the cosimplicial
groups of cartesian modules over one admissible nerve: the free resolution of the section is then
computed in finitely many steps.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.2.

## Main results

* `InfinityCat.FreeSections.isCardinalCompact_of_cartesianTransport`
-/

universe w w' u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open DerivedGeometry.SupportConditions (IsAdmissible NerveModule)
open InfinityFoundations

noncomputable section

namespace InfinityCat.FreeSections

variable {B : Type u} [Category.{0} B] {X : SSet.{u}} {p : X ⟶ nerve B} [InnerFibration p]
  (hp : IsCoCartesianFibration p)
  (hfib : ∀ s, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
    IsPresentable.{w} (fibre p s : SSet.{u}))
  (hF : ∀ (s t : (nerve B) _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
    IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T)
  {C : SSet.{u}} (v : C ⟶ (sectionsIn p Set.univ : SSet.{u}))
  (hvc : ∀ b, SSet.PreservesSmallColimits.{w} (v ≫ value p Set.univ b))

include hp hfib hF hvc in
/-- A functor into all sections whose values preserve small colimits preserves them. -/
theorem preservesSmallColimits_of_values [Quasicategory C] :
    SSet.PreservesSmallColimits.{w} v := by
  have : Quasicategory (sectionsIn p Set.univ : SSet.{u}) :=
    quasicategory_fullSections_of_quasicategory
  refine (preservesSmallColimits_iff _).2 fun L hL h y hh => ?_
  have := fun b : B => quasicategory_fibre p (nerveEquiv.symm b)
  refine (isColimitCocone_fullSections_iff (E := ∅) hp (fun s => ?_) (fun f => ?_)
    (fun _ _ => iff_of_true trivial fun _ h => absurd h (Set.notMem_empty _))
    (ι₁_comp_comp_eq_const v hh.1)).2 fun k => ?_
  · obtain ⟨_, hs⟩ := hfib s
    exact hs.hasColimitsOfShape hL
  · obtain ⟨T, hT⟩ := hp.exists_isAssociatedFunctor f
    exact ⟨T, hT, preservesColimitsOfShape_associatedFunctor hp hF f T hT L hL⟩
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective k
    exact Eq.mp (congrArg (fun φ => IsColimitCocone φ _) (Category.assoc h v _).symm)
      ((preservesSmallColimits_iff _).1 (hvc b) L hL h y hh)

variable [UnivLE.{w, u}] [Quasicategory (sectionsIn p Set.univ : SSet.{u})]
  [∀ b, Preadditive ((truncation 2).obj
    (fibre p (nerveEquiv.symm b) : SSet.{u})).HomotopyCategory]

include hp hfib hF hvc in
/-- **Compact sections over the semisimplices.** -/
theorem isCardinalCompact_of_cartesianTransport [Quasicategory C]
    (hst : ∀ s, IsStableCategory (fibre p s : SSet.{u}))
    (Δ : SemiSimplexCategory ⥤ B) [Δ.Full] [Δ.Faithful] (hΔ : ∀ b, ∃ n : ℕ, Δ.obj ⦋n⦌ₛ = b)
    (hfin : ∀ (n : ℕ) d, Finite (Δ.obj ⦋n⦌ₛ ⟶ d))
    (hC : IsStableCategory C) (hcC : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C)
    (hv : SSet.Quasicategory.IsFullyFaithful v) {x : C _⦋0⦌}
    (hx : ∀ {d e : B} (θ : d ⟶ e),
      IsCoCartesianEdge p (((homVertexEquiv _ X).symm (v.app _ x).1).app _ (nerve.edgeMk θ).edge))
    (hxc : ∀ n : ℕ, SSet.IsCardinalCompact.{w} Cardinal.aleph0
      ((v ≫ value p Set.univ (Δ.obj ⦋n⦌ₛ)).app _ x))
    {U : FintypeCat.{0} ⥤ CommRingCat.{w'}} {m : ℕ} (hU : IsAdmissible U m)
    (hM : ∀ y : C _⦋0⦌, ∃ M : NerveModule U, NerveModule.IsCartesian M ∧
      ∃ e : ∀ n : ℕ, ((NerveModule.cochains U).obj M).X n ≃+
          ((mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ x)) ⟶
            (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ y))),
        ∀ n z, e (n + 1) (((NerveModule.cochains U).obj M).d n (n + 1) z) =
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
            (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
              (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ)
              (Δ.map (SemiSimplexCategory.semiFace i)) _ (e n z)) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x := by
  -- the sections
  let W : SSet.{u} := (sectionsIn p Set.univ : SSet.{u})
  have hW : IsStableCategory W := isStableCategory_sectionsIn hp hfib hF hst
  have : Quasicategory W := hW.quasicategory
  have := fun b : B => quasicategory_fibre p (nerveEquiv.symm b)
  let := suspensionHasShift hW
  let φW := suspensionShiftIso hW
  let : Preadditive (hoFunctor.obj W) := hoPreadditive hW
  let : Preadditive ((truncation 2).obj W).HomotopyCategory :=
    inferInstanceAs (Preadditive (hoFunctor.obj W))
  have := hasZeroObject_hoFunctor hW.exists_zero
  have := additive_shiftFunctor_hoFunctor hW
  let := cofiberPretriangulated hW φW
  have := isTriangulated_of_isCofiberTriangle hW (φ := φW) fun _ => Iff.rfl
  -- the fibres
  let E : ℕ → SSet.{u} := fun n => (fibre p (nerveEquiv.symm (Δ.obj ⦋n⦌ₛ)) : SSet.{u})
  have hE : ∀ n, IsStableCategory (E n) := fun n => hst _
  have : ∀ n, Quasicategory (E n) := fun n => (hE n).quasicategory
  let (n : ℕ) := suspensionHasShift (hE n)
  let φE := fun n => suspensionShiftIso (hE n)
  let (n : ℕ) : Preadditive (hoFunctor.obj (E n)) :=
    ‹∀ b, Preadditive ((truncation 2).obj
      (fibre p (nerveEquiv.symm b) : SSet.{u})).HomotopyCategory› (Δ.obj ⦋n⦌ₛ)
  have := fun n => hasZeroObject_hoFunctor (hE n).exists_zero
  have := fun n => additive_shiftFunctor_hoFunctor (hE n)
  let (n : ℕ) := cofiberPretriangulated (hE n) (φE n)
  -- `C`
  let := suspensionHasShift hC
  let φC := suspensionShiftIso hC
  let : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC φC
  -- exactness
  have hcW := isCocomplete_sectionsIn hp hfib hF
  have hval := fun b => preservesSmallColimits_value hp hfib hF b
  have htG : ∀ n, ∃ h : (hoFunctor.map (value p Set.univ (Δ.obj ⦋n⦌ₛ))).toFunctor.CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _
        (hoFunctor.map (value p Set.univ (Δ.obj ⦋n⦌ₛ))).toFunctor h _ _ _ _ _ _ _ _ := fun n =>
    exists_isTriangulated_of_preservesSmallColimits (hval _) (hE n).exists_zero φW (φE n)
      hW.exists_zero (hasColimitsOfShape_of_isCocomplete hcW fun _ => inferInstance)
      (fun _ => Iff.rfl) fun _ => Iff.rfl
  choose hGs hGt using htG
  let G : ∀ n : ℕ, hoFunctor.obj W ⥤ hoFunctor.obj (E n) :=
    fun n => mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))
  let (n : ℕ) : (G n).CommShift ℤ := hGs n
  have (n : ℕ) : (G n).IsTriangulated := hGt n
  have hadd : ∀ b, (mapHo (value p Set.univ b)).Additive := fun b => by
    obtain ⟨n, rfl⟩ := hΔ b
    exact (inferInstance : (G n).Additive)
  obtain ⟨hΦs, hΦt⟩ := exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_of_values hp hfib hF v hvc) hW.exists_zero φC φW hC.exists_zero hcC
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  let Φ : hoFunctor.obj C ⥤ hoFunctor.obj W := mapHo v
  let : Φ.CommShift ℤ := hΦs
  have : Φ.IsTriangulated := hΦt
  have : Φ.Additive := inferInstance
  have : Φ.Full := full_mapHomotopyCategory_of_isFullyFaithful hv
  have : Φ.Faithful := faithful_mapHomotopyCategory_of_isFullyFaithful hv
  -- countable sums
  obtain ⟨hcop, hcopG⟩ := hasCoproducts_sectionsIn hp hfib hF
  let eN : Discrete (ULift.{w} ℕ) ≌ Discrete ℕ := Discrete.equivalence Equiv.ulift
  have : Limits.HasColimitsOfShape (Discrete ℕ) (hoFunctor.obj W) :=
    @Limits.hasColimitsOfShape_of_equivalence _ _ _ _ _ _ eN (hcop (ULift.{w} ℕ))
  have (n : ℕ) : Limits.PreservesColimitsOfShape (Discrete ℕ) (G n) := by
    have := hcopG (Δ.obj ⦋n⦌ₛ) (ULift.{w} ℕ)
    have : Limits.PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (G n) := this
    exact Limits.preservesColimitsOfShape_of_equiv eN (G n)
  -- the free resolution
  have hpc : ∀ b, SSet.HasFiniteColimits (fibre p (nerveEquiv.symm b) : SSet.{u}) := fun b =>
    hasFiniteColimits_of_stable (hst _)
  obtain ⟨L, η, hη, hfree⟩ := exists_simplexTransport_isFree Δ hfin hp hpc
    (fun {d e} θ {T} hT => by
      have := fun b : B => quasicategory_fibre p (nerveEquiv.symm b)
      exact (isRightExact_iff_isColimitCocone T).2 fun L _ h y hh =>
        preservesColimitsOfShape_associatedFunctor hp hF _ T hT L
          (fun _ => Countable.toSmall _) h y hh) hx
  obtain ⟨R⟩ := (hfree.isLevelwiseResolution (G := G)).nonempty_resolutionTower
  -- the values detect isomorphisms
  have hG : ∀ {a a' : hoFunctor.obj W} (f : a ⟶ a'), (∀ n, IsIso ((G n).map f)) → IsIso f :=
    fun f hf => isIso_of_isIso_values (fun n : ℕ => Δ.obj ⦋n⦌ₛ) hΔ f hf
  obtain ⟨N, hN⟩ := hU.exists_bound
  refine isCardinalCompact_of_resolutionTower φC hC hcC hG φE hE
    (fun n => hasColimitsOfShape_of_hasFiniteColimits (hpc _) _)
    (fun n => v ≫ value p Set.univ (Δ.obj ⦋n⦌ₛ))
    (fun n K hK q c _ hc => hvc _ K hK q c hc)
    (fun n => eqToIso (mapHo_comp v _).symm) R hfree.d_comp_d id
    (fun n => (v ≫ value p Set.univ (Δ.obj ⦋n⦌ₛ)).app _ x) hxc η hη (N := N)
    fun Y s j hs f hf => ?_
  let Yj : hoFunctor.obj C := Y⟦j⟧
  obtain ⟨y, hy⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C) Yj
  have hy' : hoObj y = Y⟦j⟧ := hy
  obtain ⟨M, hMc, e, he⟩ := hM y
  let L' : ℕ → hoFunctor.obj W := L
  let i : Φ.obj (hoObj y) ≅ (Φ.obj Y)⟦j⟧ :=
    Φ.mapIso (eqToIso hy') ≪≫ (Φ.commShiftIso j).app Y
  let η' : ∀ n, (G n).obj (Φ.obj (hoObj x)) ⟶ (G n).obj (L' n) := η
  let gen : ∀ n, (L' n ⟶ Φ.obj (hoObj y)) ≃+
      ((G n).obj (Φ.obj (hoObj x)) ⟶ (G n).obj (Φ.obj (hoObj y))) := fun n =>
    AddEquiv.ofBijective (AddMonoidHom.mk' (fun g => η' n ≫ (G n).map g)
      fun g g' => by rw [Functor.map_add, Preadditive.comp_add]) (hη n _)
  let e' : ∀ n, ((NerveModule.cochains U).obj M).X n ≃+
      ((G n).obj (Φ.obj (hoObj x)) ⟶ (G n).obj (Φ.obj (hoObj y))) := e
  let eM : ∀ n, ((NerveModule.cochains U).obj M).X n ≃+ (L' n ⟶ (Φ.obj Y)⟦j⟧) := fun n =>
    ((e' n).trans (gen n).symm).trans
      (AddEquiv.ofBijective (AddMonoidHom.mk' (fun g : L' n ⟶ Φ.obj (hoObj y) => g ≫ i.hom)
        fun g g' => Preadditive.add_comp _ _ _ g g' i.hom)
        ⟨fun g g' h => (cancel_mono i.hom).1 h, fun g => ⟨g ≫ i.inv, by simp⟩⟩)
  refine DerivedGeometry.SupportConditions.exists_comp_of_cochains eM (fun n z => ?_)
    (hN M hMc) hs f hf
  change (gen (n + 1)).symm _ ≫ i.hom = hfree.d n ≫ (gen n).symm (e' n z) ≫ i.hom
  refine (congrArg (· ≫ i.hom) ((gen (n + 1)).symm_apply_eq.2 ?_)).trans (Category.assoc _ _ _)
  refine Eq.trans ?_ (hfree.comp_map_d_comp n ((gen n).symm (e' n z))).symm
  refine Eq.trans ?_ (congrArg _ ((gen n).apply_symm_apply (e' n z))).symm
  refine Eq.trans ?_
    (CategoryTheory.Pretriangulated.SimplexTransport.coboundary_apply _ _ n _).symm
  refine (he n z).trans (Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_)
  exact congrArg (fun θ => (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
      (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ) θ _ (e' n z))
    (congrArg Δ.map (SectionArrows.semiHom_δ i).symm)

end InfinityCat.FreeSections
