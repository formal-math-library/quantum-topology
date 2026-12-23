import Canon.Bridge.Proofs.InfinityCat.FreeSections.CompactSection
import Canon.Bridge.Proofs.InfinityCat.FreeSections.Resolution
import Canon.Lemmas.DerivedGeometry.SupportConditions.TotalisationOfResolutionExact

/-!
# Morphisms of sections over the semisimplices with exact cochains

Let `p` be a family of stable presentable infinity-categories over the semisimplices and `v` an
exact functor from a stable infinity-category `C` to all sections of `p`.  When the section of an
object `x` is coCartesian and, for every object, the maps between the values transported along
the faces form a complex exact in positive degrees, augmented by the morphisms of `C`, then `v`
is bijective on the morphisms out of `x`: this is descent of morphisms along the semisimplices.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `InfinityCat.FreeSections.bijective_map_of_exact_transport`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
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
  [UnivLE.{w, u}] [Quasicategory (sectionsIn p Set.univ : SSet.{u})]
  [∀ b, Preadditive ((truncation 2).obj
    (fibre p (nerveEquiv.symm b) : SSet.{u})).HomotopyCategory]

include hp hfib hF hvc in
/-- **Exact transported cochains make a functor into sections bijective on morphisms.** -/
theorem bijective_map_of_exact_transport [Quasicategory C]
    (hst : ∀ s, IsStableCategory (fibre p s : SSet.{u}))
    (Δ : SemiSimplexCategory ⥤ B) [Δ.Full] [Δ.Faithful] (hΔ : ∀ b, ∃ n : ℕ, Δ.obj ⦋n⦌ₛ = b)
    (hfin : ∀ (n : ℕ) d, Finite (Δ.obj ⦋n⦌ₛ ⟶ d))
    (hC : IsStableCategory C) (hcC : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C) {x : C _⦋0⦌}
    (hx : ∀ {d e : B} (θ : d ⟶ e),
      IsCoCartesianEdge p (((homVertexEquiv _ X).symm (v.app _ x).1).app _ (nerve.edgeMk θ).edge))
    (hex : ∀ (y : C _⦋0⦌) (n : ℕ)
      (a : (mapHo (value p Set.univ (Δ.obj ⦋n + 1⦌ₛ))).obj (HomotopyCategory.mk (v.app _ x)) ⟶
        (mapHo (value p Set.univ (Δ.obj ⦋n + 1⦌ₛ))).obj (HomotopyCategory.mk (v.app _ y))),
      ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
        (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
          (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ)
          (Δ.map (SemiSimplexCategory.semiFace i)) _ a = 0 →
      ∃ b, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
          (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ)
          (Δ.map (SemiSimplexCategory.semiFace i)) _ b = a)
    (hinj : ∀ y : C _⦋0⦌, Function.Injective fun g : hoObj x ⟶ hoObj y =>
      (mapHo (value p Set.univ (Δ.obj ⦋0⦌ₛ))).map ((mapHo v).map g))
    (hsurj : ∀ (y : C _⦋0⦌)
      (a : (mapHo (value p Set.univ (Δ.obj ⦋0⦌ₛ))).obj (HomotopyCategory.mk (v.app _ x)) ⟶
        (mapHo (value p Set.univ (Δ.obj ⦋0⦌ₛ))).obj (HomotopyCategory.mk (v.app _ y))),
      ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
        (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
          (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ)
          (Δ.map (SemiSimplexCategory.semiFace i)) _ a = 0 →
      ∃ g : hoObj x ⟶ hoObj y,
        (mapHo (value p Set.univ (Δ.obj ⦋0⦌ₛ))).map ((mapHo v).map g) = a)
    (y : C _⦋0⦌) :
    Function.Bijective ((mapHo v).map : (hoObj x ⟶ hoObj y) → _) := by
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
  -- the values detect isomorphisms
  have hG : ∀ {a a' : hoFunctor.obj W} (f : a ⟶ a'), (∀ n, IsIso ((G n).map f)) → IsIso f :=
    fun {a a'} f hf => isIso_of_isIso_values (fun n : ℕ => Δ.obj ⦋n⦌ₛ) hΔ f hf
  let x' : hoFunctor.obj W := Φ.obj (hoObj x)
  let y₀ : hoFunctor.obj C := hoObj y
  let L' : ℕ → hoFunctor.obj W := L
  let η' : ∀ n, (G n).obj x' ⟶ (G n).obj (L' n) := η
  let A : CategoryTheory.Pretriangulated.SimplexTransport G x' :=
    (valueArrows p Set.univ).simplexTransport (isFibreModel_fibreι p)
      (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ) Δ hη
  have hfree' : A.IsFree L' η' := hfree
  have hD : ∀ (M : hoFunctor.obj W) n a, A.coboundary M n a = ∑ i : Fin (n + 2),
      (-1 : ℤ) ^ (i : ℕ) • (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
        (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ)
        (Δ.map (SemiSimplexCategory.semiFace i)) M a := fun M n a => by
    refine (CategoryTheory.Pretriangulated.SimplexTransport.coboundary_apply A _ n a).trans
      (Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_)
    exact congrArg (fun θ => (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
      (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ) θ M a)
      (congrArg Δ.map (SectionArrows.semiHom_δ i))
  have hexj : ∀ n (j : ℤ) (a : (G (n + 1)).obj x' ⟶ (G (n + 1)).obj ((Φ.obj y₀)⟦j⟧)),
      A.coboundary _ (n + 1) a = 0 → ∃ b, A.coboundary _ n b = a := fun n j a ha => by
    let Yj : hoFunctor.obj C := y₀⟦j⟧
    obtain ⟨z, hz⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C) Yj
    have hz' : hoObj z = y₀⟦j⟧ := hz
    let ι : Φ.obj (hoObj z) ≅ (Φ.obj y₀)⟦j⟧ :=
      Φ.mapIso (eqToIso hz') ≪≫ (Φ.commShiftIso j).app y₀
    obtain ⟨b, hb⟩ := hex z n (a ≫ (G (n + 1)).map ι.inv)
      ((hD _ _ _).symm.trans ((A.coboundary_natural ι.inv a).trans
        ((congrArg (· ≫ _) ha).trans Limits.zero_comp)))
    refine ⟨b ≫ (G n).map ι.hom, (A.coboundary_natural ι.hom b).trans ?_⟩
    refine (congrArg (· ≫ _) ((hD _ _ _).trans hb)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (((G (n + 1)).map_comp _ _).symm.trans
      ((congrArg (G (n + 1)).map ι.inv_hom_id).trans ((G (n + 1)).map_id _)))).trans
        (Category.comp_id a))
  let z₀ := (shiftFunctorZero (hoFunctor.obj W) ℤ).app (Φ.obj y₀)
  constructor
  · intro g g' h
    exact hinj y (congrArg (G 0).map h)
  · intro f
    have h0 : A.coboundary x' 0 (𝟙 ((G 0).obj x')) = 0 := by
      rw [CategoryTheory.Pretriangulated.SimplexTransport.coboundary_apply, Fin.sum_univ_two]
      simp [A.act_self]
    have hf : A.coboundary (Φ.obj y₀) 0 ((G 0).map f) = 0 := by
      rw [← Category.id_comp ((G 0).map f)]
      exact (A.coboundary_natural f (𝟙 _)).trans ((congrArg (· ≫ _) h0).trans Limits.zero_comp)
    obtain ⟨g, hg⟩ := hsurj y ((G 0).map f) ((hD _ _ _).symm.trans hf)
    refine ⟨g, (cancel_mono z₀.inv).1 (hfree'.injective_map_zero_of_exact hG hexj 0 ?_)⟩
    exact ((G 0).map_comp (Φ.map g) z₀.inv).trans
      ((congrArg (· ≫ (G 0).map z₀.inv) hg).trans ((G 0).map_comp f z₀.inv).symm)

end InfinityCat.FreeSections
