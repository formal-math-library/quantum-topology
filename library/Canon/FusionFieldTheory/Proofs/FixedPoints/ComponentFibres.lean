/-
Maps whose homotopy fibres are empty or contractible, and fibres of squares of such maps.
-/
import Canon.CobordismLow.Powers.Proofs.Components
import Canon.Lemmas.FusionFieldTheory.FixedPoints.ComponentEquivalence
import Canon.FusionFieldTheory.Proofs.FixedPoints.RetractFibres
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Components

/-!
# Weak equivalences onto components and fibres

A map of Kan complexes is a weak equivalence onto the components which it meets exactly when the
homotopy fibres fill all boundaries of positive dimension. This property passes to the map of
homotopy fibres over a point induced by a square whose map into the fibre product has it.

* `FusionFieldTheory.liftsFrom_one_of_componentsLift`,
  `FusionFieldTheory.isWeakEquivalence_componentsLift_range_of_liftsFrom`: the characterisation.
* `FusionFieldTheory.liftsFrom_hoPullback_snd_fibreMap`: the map of fibres of a square.
* `FusionFieldTheory.homotopyClass_eq_of_comp`: such a map detects homotopy of maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra HigherCat

open Canon (componentsLift)

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {W P R E B : SSet.{u}}

/-- A weak equivalence onto components has homotopy fibres filling boundaries of positive
dimension. -/
theorem liftsFrom_one_of_componentsLift [SSet.KanComplex W] [SSet.KanComplex P] (m : W ⟶ P)
    {S : Set (SSet.π₀ P)} {h : ∀ w, SSet.π₀.mk (m.app (op ⦋0⦌) w) ∈ S}
    (hm : Canon.IsWeakEquivalence (componentsLift S m h)) :
    LiftsFrom (hoPullback.snd m (𝟙 P)) 1 := by
  have := liftsFrom_one_of_componentEquivalence
    (CobordismLow.Powers.isComponentInclusion_componentsSubcomplex S)
    ((Bridge.isWeakEquivalence_iff _).1 hm)
  rwa [Canon.componentsLift_ι] at this

/-- A map with homotopy fibres filling boundaries of positive dimension is a weak equivalence
onto the components which it meets. -/
theorem isWeakEquivalence_componentsLift_range_of_liftsFrom [SSet.KanComplex W]
    [SSet.KanComplex P]
    (m : W ⟶ P) (hm : LiftsFrom (hoPullback.snd m (𝟙 P)) 1) :
    Canon.IsWeakEquivalence
      (componentsLift (Set.range (SSet.mapπ₀ m)) m (Canon.mapπ₀_mem_range m)) := by
  let q := hoPullback.snd m (𝟙 P)
  let l : W ⟶ hoPullback m (𝟙 P) := hoPullback.lift (a := 𝟙 W) (b := m) (by simp)
  have hl : HigherCat.IsWeakEquivalence l := isWeakEquivalence_hoPullback_lift_id m
  have : Fibration q := fibration_hoPullback_snd m (𝟙 P)
  have hlq : l ≫ q = m := hoPullback.lift_snd _
  have hq : ∀ e, SSet.π₀.mk (q.app (op ⦋0⦌) e) ∈ Set.range (SSet.mapπ₀ m) := fun e => by
    obtain ⟨w, hw⟩ := hl.bijective_mapπ₀.2 (SSet.π₀.mk e)
    exact ⟨w, by rw [← SSet.mapπ₀_mk, ← hw, ← SSet.mapπ₀_comp_apply, hlq]⟩
  let S := Canon.componentsSubcomplex P (Set.range (SSet.mapπ₀ m))
  let k : hoPullback m (𝟙 P) ⟶ (S : SSet.{u}) := componentsLift _ q hq
  have hk : HigherCat.IsWeakEquivalence k := by
    refine CobordismLow.isWeakEquivalence_of_rlp fun i _ => ?_
    have : (MorphismProperty.monomorphisms SSet.{u}).rlp k := by
      rw [SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      refine ⟨fun {a σ} sq => ?_⟩
      have hkι : k ≫ S.ι = q := Canon.componentsLift_ι _ _ _
      suffices ∃ s : Δ[n] ⟶ hoPullback m (𝟙 P), ∂Δ[n].ι ≫ s = a ∧ s ≫ q = σ ≫ S.ι by
        obtain ⟨s, hs, hsq⟩ := this
        exact CommSq.HasLift.mk'
          { l := s
            fac_left := hs
            fac_right := (cancel_mono S.ι).1 (by rw [Category.assoc, hkι, hsq]) }
      rcases n with _ | n
      · -- every component which is met contains an image
        let t : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
        obtain ⟨w, hw⟩ : SSet.π₀.mk ((σ ≫ S.ι).app (op ⦋0⦌) t) ∈ Set.range (SSet.mapπ₀ m) := by
          rw [NatTrans.comp_app_apply]
          exact Canon.π₀_mk_mem_of_componentsSubcomplex _ _
        obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
        rw [SSet.mapπ₀_mk, ← hlq, NatTrans.comp_app_apply] at hw
        refine Core.exists_boundary_lift a (σ ≫ S.ι) ?_ hw fun a' ha' =>
          ⟨SSet.const (l.app _ w), ?_, by rw [SSet.const_comp]⟩
        · ext
        · ext
      · have := hm (n + 1) (Nat.le_add_left 1 n)
        have sq' : CommSq a (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι q (σ ≫ S.ι) :=
          ⟨by rw [← hkι, reassoc_of% sq.w]⟩
        exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
    exact this i (MorphismProperty.monomorphisms.infer_property i)
  have e : l ≫ k = componentsLift (Set.range (SSet.mapπ₀ m)) m (Canon.mapπ₀_mem_range m) :=
    (cancel_mono S.ι).1 (by rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι,
      hlq])
  rw [← e]
  exact (Bridge.isWeakEquivalence_iff _).2 (hl.comp hk)

/-- A map with homotopy fibres filling boundaries of positive dimension detects homotopy. -/
theorem homotopyClass_eq_of_comp [SSet.KanComplex W] [SSet.KanComplex P] (m : W ⟶ P)
    (hm : LiftsFrom (hoPullback.snd m (𝟙 P)) 1) {K : SSet.{u}} {u v : K ⟶ W}
    (h : HomotopyClass.mk (u ≫ m) = HomotopyClass.mk (v ≫ m)) :
    HomotopyClass.mk u = HomotopyClass.mk v := by
  let S := Canon.componentsSubcomplex P (Set.range (SSet.mapπ₀ m))
  let k : W ⟶ (S : SSet.{u}) := componentsLift _ m (Canon.mapπ₀_mem_range m)
  have hk := (Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_componentsLift_range_of_liftsFrom m hm)
  have : SSet.KanComplex (S : SSet.{u}) :=
    (CobordismLow.Powers.isComponentInclusion_componentsSubcomplex _).kanComplex
  -- the homotopy stays among the components which are met
  have hS : HomotopyClass.mk (u ≫ k) = HomotopyClass.mk (v ≫ k) := by
    rw [← Canon.componentsLift_ι (Set.range (SSet.mapπ₀ m)) m (Canon.mapπ₀_mem_range m),
      ← Category.assoc, ← Category.assoc] at h
    obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq h
    have hvert : ∀ z : (K ⊗ (Δ[1] : SSet.{u})) _⦋0⦌,
        SSet.π₀.mk (H.h.app _ z) ∈ Set.range (SSet.mapπ₀ m) := by
      rintro ⟨x, t⟩
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases i
      · refine (congrArg (fun y => SSet.π₀.mk y ∈ Set.range (SSet.mapπ₀ m))
          (congrArg (fun φ => φ.app (op ⦋0⦌) x) H.h₀)).mpr ?_
        exact Canon.π₀_mk_mem_of_componentsSubcomplex _ _
      · refine (congrArg (fun y => SSet.π₀.mk y ∈ Set.range (SSet.mapπ₀ m))
          (congrArg (fun φ => φ.app (op ⦋0⦌) x) H.h₁)).mpr ?_
        exact Canon.π₀_mk_mem_of_componentsSubcomplex _ _
    refine HomotopyClass.mk_eq_of_homotopy
      { h := componentsLift _ H.h hvert, h₀ := ?_, h₁ := ?_, rel := ?_ }
    · rw [← cancel_mono S.ι, Category.assoc, Canon.componentsLift_ι, H.h₀]
      rfl
    · rw [← cancel_mono S.ι, Category.assoc, Canon.componentsLift_ι, H.h₁]
      rfl
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  obtain ⟨Ψ, hΨ, -⟩ := hk.exists_homotopyInverse
  have hback : ∀ w : K ⟶ W, HomotopyClass.mk w = HomotopyClass.mk ((w ≫ k) ≫ Ψ) := fun w => by
    rw [Category.assoc]
    refine Eq.trans ?_ (HomotopyClass.mk_comp_congr_right w hΨ.symm)
    rw [Category.comp_id]
  rw [hback u, hback v]
  exact HomotopyClass.mk_comp_congr_left hS Ψ

/-- **Fibres of a square.** For a square whose map into the fibre product along a Kan fibration
`g` has homotopy fibres filling boundaries of positive dimension, so has the map of homotopy
fibre products with any Kan complex over the first base, such as a point. -/
theorem liftsFrom_hoPullback_snd_fibreMap [SSet.KanComplex W] [SSet.KanComplex R]
    [SSet.KanComplex E] [SSet.KanComplex B] {T : SSet.{u}} [SSet.KanComplex T] {f : W ⟶ R}
    {g : E ⟶ B} [Fibration g] {a : W ⟶ E}
    {b : R ⟶ B} (w : f ≫ b = a ≫ g)
    (hm : LiftsFrom (hoPullback.snd (pullback.lift f a w) (𝟙 _)) 1) (r : T ⟶ R) :
    LiftsFrom (hoPullback.snd
      (hoPullback.map (f := f) (g := r) (f' := g) (g' := r ≫ b) a (𝟙 _) b w
        (Category.id_comp _).symm) (𝟙 _)) 1 := by
  let p₁ := pullback.fst b g
  let p₂ := pullback.snd b g
  have : Fibration p₁ := fibration_of_isPullback (IsPullback.of_hasPullback b g).flip
  have : SSet.KanComplex (pullback b g) := isFibrant_of_fibration p₁
  let m : W ⟶ pullback b g := pullback.lift f a w
  let q := hoPullback.snd m (𝟙 (pullback b g))
  have : Fibration q := fibration_hoPullback_snd m (𝟙 _)
  have := kanComplex_hoPullback m (𝟙 (pullback b g))
  let l : W ⟶ hoPullback m (𝟙 (pullback b g)) :=
    hoPullback.lift (a := 𝟙 W) (b := m) (by simp)
  have hfac : l ≫ q ≫ p₁ = f := by
    rw [← Category.assoc, hoPullback.lift_snd, pullback.lift_fst]
  -- the fibres of the first projection
  have := kanComplex_hoPullback f r
  have := kanComplex_hoPullback p₁ r
  have := kanComplex_hoPullback (q ≫ p₁) r
  have := kanComplex_hoPullback g (r ≫ b)
  let α₁ := hoPullback.map (f := f) (g := r) (f' := q ≫ p₁) (g' := r) l (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, hfac]) (by simp)
  have hα₁ : HigherCat.IsWeakEquivalence α₁ :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_hoPullback_lift_id m)
      (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _) _ _
  let α₂ := hoPullback.map (f := q ≫ p₁) (g := r) (f' := p₁) (g' := r) q (𝟙 _) (𝟙 _)
    (by simp) (by simp)
  have sq₂ : IsPullback α₂ (hoPullback.fst (q ≫ p₁) r) (hoPullback.fst p₁ r) q :=
    isPullback_hoPullback_map_fst q p₁ r
  have : Fibration α₂ := fibration_of_isPullback sq₂.flip
  have hα₂ : LiftsFrom (hoPullback.snd α₂ (𝟙 _)) 1 :=
    (liftsFrom_hoPullback_snd_iff_liftsFrom α₂).2 (LiftsFrom.of_isPullback sq₂.flip hm)
  let α₃ := hoPullback.map (f := p₁) (g := r) (f' := g) (g' := r ≫ b) p₂ (𝟙 _) b
    pullback.condition (Category.id_comp _).symm
  have hα₃ : HigherCat.IsWeakEquivalence α₃ := by
    have sqF : IsPullback (pullback.fst p₁ r) (pullback.snd p₁ r) p₁ r :=
      IsPullback.of_hasPullback _ _
    have sqE : IsPullback (pullback.fst p₁ r ≫ p₂) (pullback.snd p₁ r) g (r ≫ b) :=
      sqF.paste_horiz (IsPullback.of_hasPullback b g).flip
    let j := hoPullback.lift (a := pullback.fst p₁ r) (b := pullback.snd p₁ r) (f := p₁) (g := r)
      sqF.w
    let j' := hoPullback.lift (a := pullback.fst p₁ r ≫ p₂) (b := pullback.snd p₁ r) (f := g)
      (g := r ≫ b) sqE.w
    have e : j ≫ α₃ = j' := by
      refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [j, j', α₃]
      · simp [j, j', α₃]
      · have h := (congrArg (· ≫ pathSpace.const B) sqE.w).symm
        simpa [j, j', α₃, hoPullback.lift_eq_mk, pathSpace.const_map, p₂, p₁,
          pullback.condition_assoc] using h
    exact HigherCat.IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst sqF)
      (e ▸ isWeakEquivalence_hoPullback_lift_of_fibration_fst sqE)
  let Φ := hoPullback.map (f := f) (g := r) (f' := g) (g' := r ≫ b) a (𝟙 _) b w
    (Category.id_comp _).symm
  have hΦ : Φ ≫ 𝟙 _ = α₁ ≫ α₂ ≫ α₃ := by
    have hla : l ≫ q ≫ p₂ = a := by
      rw [← Category.assoc, hoPullback.lift_snd, pullback.lift_snd]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [Φ, α₁, α₂, α₃, hla]
    · simp [Φ, α₁, α₂, α₃]
    · simp [Φ, α₁, α₂, α₃]
  refine (liftsFrom_hoPullback_snd_iff (f' := α₂ ≫ α₃) (α := α₁) (k := 𝟙 _) hΦ hα₁
    (isWeakEquivalence_of_isIso _)).2 ?_
  exact (liftsFrom_hoPullback_snd_iff (f := α₂) (α := 𝟙 _) (k := α₃) (Category.id_comp _).symm
    (isWeakEquivalence_of_isIso _) hα₃).1 hα₂

end FusionFieldTheory
