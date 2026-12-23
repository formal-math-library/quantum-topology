import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.SelfTensoredFibrations
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.MonoidNerveEdges

/-!
# The fibres of the two actions on itself

The marked source identifies the fibre of either action over `[n]` with the fibre over `[n + 1]`
of the monoidal infinity-category, and under this identification forgetting the marked entry is
the functor associated to leaving out the last, respectively the first, vertex.

## Main results

* `InfinityCat.selfTensored.areEquivalentMaps_toOperad`
* `InfinityCat.selfTensored.isCategoricalEquivalence_toOperad_last`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed SSet

namespace InfinityCat

/-- The map of fibres of a map over a map of the bases. -/
noncomputable def fibreMapTo {X Y S T : SSet.{u}} {qX : X ⟶ S} {qY : Y ⟶ T} (F : X ⟶ Y)
    {g : S ⟶ T} (h : F ≫ qY = qX ≫ g) {s : S _⦋0⦌} {t : T _⦋0⦌} (hst : g.app _ s = t) :
    (fibre qX s : SSet.{u}) ⟶ fibre qY t :=
  Subcomplex.lift ((fibre qX s).ι ≫ F) (range_le_fibre qY t _ (by
    rw [Category.assoc, h, ← Category.assoc, fibre_ι_comp, const_comp, hst]))

/-- The map of fibres followed by the inclusion. -/
@[reassoc]
theorem fibreMapTo_ι {X Y S T : SSet.{u}} {qX : X ⟶ S} {qY : Y ⟶ T} (F : X ⟶ Y)
    {g : S ⟶ T} (h : F ≫ qY = qX ≫ g) {s : S _⦋0⦌} {t : T _⦋0⦌} (hst : g.app _ s = t) :
    fibreMapTo F h hst ≫ (fibre qY t).ι = (fibre qX s).ι ≫ F :=
  Subcomplex.lift_ι _ _

/-- If maps extend along monomorphisms over the base as soon as their images extend, then the
maps of fibres are trivial fibrations. -/
theorem rlp_fibreMapTo {X Y S T : SSet.{u}} {qX : X ⟶ S} {qY : Y ⟶ T} (F : X ⟶ Y)
    {g : S ⟶ T} (h : F ≫ qY = qX ≫ g)
    (hext : ∀ {A K : SSet.{u}} (i : A ⟶ K) [Mono i] (σ : A ⟶ X) (τ : K ⟶ S) (a : K ⟶ Y),
      σ ≫ qX = i ≫ τ → a ≫ qY = τ ≫ g → i ≫ a = σ ≫ F →
        ∃ σ' : K ⟶ X, i ≫ σ' = σ ∧ σ' ≫ qX = τ ∧ σ' ≫ F = a)
    {s : S _⦋0⦌} {t : T _⦋0⦌} (hst : g.app _ s = t) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fibreMapTo F h hst) := by
  intro A K i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨σ', h₁, h₂, h₃⟩ := hext i (a ≫ (fibre qX s).ι) (SSet.const s) (b ≫ (fibre qY t).ι)
    (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
    (by rw [Category.assoc, fibre_ι_comp, comp_const, const_comp, hst])
    (by rw [← reassoc_of% sq.w, fibreMapTo_ι, Category.assoc])
  refine ⟨⟨⟨Subcomplex.lift σ' (range_le_fibre qX s _ h₂), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibre qX s).ι, Category.assoc, Subcomplex.lift_ι, h₁]
  · rw [← cancel_mono (fibre qY t).ι, Category.assoc, fibreMapTo_ι, ← Category.assoc,
      Subcomplex.lift_ι, h₃]

/-- A family of coCartesian edges over one edge of the base is a coCartesian transformation from
its starts to its ends. -/
theorem exists_transformation {K X S : SSet.{u}} (p : X ⟶ S)
    (k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) {f : S _⦋1⦌}
    (w : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌) (hw : ihomEdge w = f)
    (hk : k ≫ (ihom (Δ[1] : SSet.{u})).map p = SSet.const w)
    (hco : ∀ y : K _⦋0⦌, IsCoCartesianEdge p (ihomEdge (k.app _ y))) :
    ∃ G : K ⊗ Δ[1] ⟶ X, IsCoCartesianTransformation p f G ∧
      ι₀ ≫ G = k ≫ arrowEnd X 0 ∧ ι₁ ≫ G = k ≫ arrowEnd X 1 := by
  refine ⟨lift (snd _ _) (fst _ _) ≫ uncurry k, ⟨?_, fun y => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, ← uncurry_natural_right, hk, uncurry_eq, lift_whiskerLeft_assoc,
      comp_const, ← hw, ihomEdge, Equiv.symm_apply_apply, ← Category.assoc (snd _ _),
      comp_lift, comp_const, Category.comp_id]
  · rw [← Category.assoc, comp_lift, lift_snd, lift_fst, ← ihomEdge_app]
    exact hco y
  · rw [← lift_const_uncurry, ← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
  · rw [← lift_const_uncurry, ← Category.assoc, comp_lift, ι₁_snd, ι₁_fst]

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

namespace NDelta

/-- The edge of the marked arrow at `[n]` leaves out the last vertex. -/
theorem ihomEdge_markedArrow (n : ℕ) :
    ihomEdge (markedArrow.{u}.app _ (pt fun _ => ⦋n⦌)) =
      (edgeOfHom (SimplexCategory.δ (Fin.last (n + 1)) : ⦋n⦌ ⟶ ⦋n + 1⦌)).edge :=
  ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋n⦌))

/-- The edge of the marked arrow at `[n]` leaves out the first vertex. -/
theorem ihomEdge_markedFirstArrow (n : ℕ) :
    ihomEdge (markedFirstArrow.{u}.app _ (pt fun _ => ⦋n⦌)) =
      (edgeOfHom (SimplexCategory.δ (0 : Fin (n + 2)) : ⦋n⦌ ⟶ ⦋n + 1⦌)).edge :=
  ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋n⦌))

/-- Adding a marked last vertex to `[n]` gives `[n + 1]`. -/
theorem addMarked_pt (n : ℕ) :
    addMarked.{u}.app _ (pt fun _ => ⦋n⦌) = pt fun _ => ⦋n + 1⦌ :=
  nerveMap_app_mk₀ _ _

/-- Adding a marked first vertex to `[n]` gives `[n + 1]`. -/
theorem addMarkedFirst_pt (n : ℕ) :
    addMarkedFirst.{u}.app _ (pt fun _ => ⦋n⦌) = pt fun _ => ⦋n + 1⦌ :=
  nerveMap_app_mk₀ _ _

/-- Every vertex of `N(Δᵒᵖ)` is some `[n]`. -/
theorem exists_eq_pt (s : (NDelta.{u} 1) _⦋0⦌) : ∃ n : ℕ, s = pt fun _ => ⦋n⦌ := by
  obtain ⟨⟨⟨x⟩⟩, rfl⟩ := nerveEquiv.symm.surjective s
  refine ⟨(x 0).len, congrArg (fun I => pt.{u} I) (funext fun k => ?_)⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rfl

end NDelta

namespace selfTensored

/-- The marked source on the fibre over `[n]`. -/
noncomputable abbrev fibreSource (p : C ⟶ NDelta.{u} 1) (n : ℕ) :
    (fibre (toBase p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      fibre p (NDelta.pt fun _ => ⦋n + 1⦌) :=
  fibreMapTo (source p) source_comp (NDelta.addMarked_pt n)

/-- On a fibre the marked source is a trivial fibration. -/
theorem rlp_fibreSource (hp : IsCoCartesianFibration p) (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fibreSource p n) :=
  rlp_fibreMapTo _ _ (fun i _ σ τ a h₁ h₂ h₃ => exists_extension hp i σ τ a h₁ h₂ h₃) _

/-- On a fibre forgetting the marked entry is, up to equivalence, leaving out the last vertex. -/
theorem areEquivalentMaps_toOperad (hp : IsCoCartesianFibration p) (n : ℕ)
    {F : (fibre p (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => ⦋n⦌)}
    (hF : IsAssociatedFunctor p
      (NDelta.edgeOfHom (SimplexCategory.δ (Fin.last (n + 1)) : ⦋n⦌ ⟶ ⦋n + 1⦌)) F) :
    AreEquivalentMaps (fibreMap (toOperad p) (rfl : toOperad p ≫ p = toBase p)
      (NDelta.pt fun _ => ⦋n⦌)) (fibreSource p n ≫ F) := by
  obtain ⟨G, hG, h₀, h₁⟩ := exists_transformation p
    ((fibre (toBase p) (NDelta.pt fun _ => ⦋n⦌)).ι ≫ (selfTensored p).ι) _
    (NDelta.ihomEdge_markedArrow n)
    (by rw [Category.assoc, ι_map, ← Category.assoc, fibre_ι_comp, const_comp])
    fun y => isCoCartesianEdge_vertex y.1
  refine hF.areEquivalentMaps_of_transformation hp hG ?_ ?_
  · exact h₀.trans ((Category.assoc _ _ _).trans (fibreMapTo_ι _ _ _).symm)
  · exact h₁.trans ((Category.assoc _ _ _).trans (Subcomplex.lift_ι _ _).symm)

/-- On a fibre the entries left after forgetting the marked one and the marked one form an
equivalence. -/
theorem isCategoricalEquivalence_toOperad_last (hp : IsDeltaMonoidal 1 p) (n : ℕ)
    {G : (fibre p (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre p (NDelta.corolla 1)}
    (hG : IsAssociatedFunctor p (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last n))) G) :
    IsCategoricalEquivalence_o
      (lift (fibreMap (toOperad p) (rfl : toOperad p ≫ p = toBase p) (NDelta.pt fun _ => ⦋n⦌))
        (fibreSource p n ≫ G)) := by
  have hc := hp.isCoCartesianFibration
  obtain ⟨F, hF⟩ := hc.exists_isAssociatedFunctor
    (NDelta.edgeOfHom (SimplexCategory.δ (Fin.last (n + 1)) : ⦋n⦌ ⟶ ⦋n + 1⦌))
  have := hc.1
  have := fun t => quasicategory_fibre p t
  have hq := (isCoCartesianFibration_toBase hc).1
  have := quasicategory_fibre (toBase p) (NDelta.pt fun _ => ⦋n⦌)
  have := quasicategory_tensor (X := (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}))
    (Y := (fibre p (NDelta.corolla 1) : SSet.{u}))
  have h := (isCategoricalEquivalence_of_rlp (rlp_fibreSource hc n)).comp
    (hp.isCategoricalEquivalence_splitLast n hF hG)
  refine h.congr_areEquivalentMaps
    (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_)
  · rw [Category.assoc, lift_fst]
    exact ((areEquivalentMaps_toOperad hc n hF).symm).trans (.of_eq (lift_fst _ _).symm)
  · rw [Category.assoc, lift_snd]
    exact .of_eq (lift_snd _ _).symm

end selfTensored

namespace rightSelfTensored

/-- The marked source on the fibre over `[n]`. -/
noncomputable abbrev fibreSource (p : C ⟶ NDelta.{u} 1) (n : ℕ) :
    (fibre (toBase p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      fibre p (NDelta.pt fun _ => ⦋n + 1⦌) :=
  fibreMapTo (source p) source_comp (NDelta.addMarkedFirst_pt n)

/-- On a fibre the marked source is a trivial fibration. -/
theorem rlp_fibreSource (hp : IsCoCartesianFibration p) (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fibreSource p n) :=
  rlp_fibreMapTo _ _ (fun i _ σ τ a h₁ h₂ h₃ => exists_extension hp i σ τ a h₁ h₂ h₃) _

end rightSelfTensored

end InfinityCat
