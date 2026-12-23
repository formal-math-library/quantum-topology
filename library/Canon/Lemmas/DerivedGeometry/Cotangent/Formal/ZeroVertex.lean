import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroSection
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.TerminalTransformation
import Canon.Lemmas.SSet.HomotopyEdge
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# The zero module is a zero object

The projection of pairs to their algebras is an inner fibration, and in each of its fibres the
zero section is a zero vertex: the two natural maps between a pair and the pair of its algebra
with the zero module are homotopies of the identity of the fibre with a constant map, and their
components at the zero section are degenerate.

## Main results

* `InfinityCat.isStronglyInitial_of_contraction`: the end of a contraction is strongly initial.
* `DerivedGeometry.Cotangent.innerFibration_toAlgebra`.
* `DerivedGeometry.Cotangent.isCoCartesianEdge_zeroSection`: the zero section takes every map of
  algebras to a coCartesian map of pairs.
* `DerivedGeometry.Cotangent.isZeroVertex_zeroObject`: the zero section is a zero vertex of the
  modules over an algebra.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace InfinityCat

open HomInitial (endMap)

/-- A vertex from whose constant map a homotopy leads to the identity, with degenerate component
at the vertex, is strongly initial. -/
theorem isStronglyInitial_of_contraction {X : SSet.{u}} [X.Quasicategory] {z : X _⦋0⦌}
    (H : (Δ[1] : SSet.{u}) ⊗ X ⟶ X) (h₀ : endMap 0 X ≫ H = SSet.const z)
    (h₁ : endMap 1 X ≫ H = 𝟙 X)
    (hz : lift (𝟙 Δ[1]) (SSet.const z) ≫ H = SSet.const z) : IsStronglyInitial z := by
  intro n σ hσ
  have hA : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ (∂Δ[n + 1] : SSet.Subcomplex _).obj (op ⦋0⦌) :=
    fun b => by simp [SSet.boundary_obj_eq_univ]
  obtain ⟨l, hl, -⟩ := HomInitial.exists_extension_zero ∂Δ[n + 1] hA (Δ[1] ◁ σ ≫ H)
    (SSet.const z) (by
      rw [lift_whiskerLeft_assoc, Category.id_comp, SSet.comp_const]
      have e : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) σ = σ ≫ endMap 0 X :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp [HomInitial.endMap])
          (by simp [HomInitial.endMap])
      rw [e, Category.assoc, h₀, SSet.comp_const])
    fun m b _ hb => by
      refine ⟨z, ?_⟩
      have hs : Function.Surjective (SSet.stdSimplex.asOrderHom b) := by
        by_contra h
        exact hb h
      obtain ⟨i, hi⟩ := hs 0
      rw [show (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hA _⟩ :
          (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n 0 from
        Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => le_antisymm
          (((SSet.stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _))]
      rw [lift_whiskerLeft_assoc, SSet.const_comp, hσ, hz, SSet.yonedaEquiv_const_one]
  refine ⟨endMap 1 _ ≫ l, ?_⟩
  rw [show ∂Δ[n + 1].ι ≫ endMap 1 _ ≫ l = endMap 1 (∂Δ[n + 1] : SSet.{u}) ≫ Δ[1] ◁ ∂Δ[n + 1].ι ≫ l
    from rfl, hl, show endMap 1 (∂Δ[n + 1] : SSet.{u}) ≫ Δ[1] ◁ σ ≫ H = σ ≫ endMap 1 X ≫ H from rfl,
    h₁, Category.comp_id]

/-- An edge whose two ends are initial over a map is coCartesian for it. -/
theorem isCoCartesianEdge_of_isInitialOver {X S : SSet.{u}} {p : X ⟶ S} {e : X _⦋1⦌}
    (h₀ : IsInitialOver p (X.δ 1 e)) (h₁ : IsInitialOver p (X.δ 0 e)) :
    IsCoCartesianEdge p e := by
  intro n σ₀ τ hw he
  let A : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, 0]
  have hA : ∀ b : (Δ[n + 2] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    simp [A, SSet.horn_obj_eq_univ]
  refine IsInitialOver.exists_extension A hA σ₀ τ hw fun m b _ hb => ?_
  -- such a simplex reaches the vertex `1`, so it starts at `0` or at `1`
  have hsur : ∀ j : Fin (n + 3), j ≠ 0 → ∃ i, SSet.stdSimplex.asOrderHom b i = j := fun j hj => by
    by_contra h
    refine hb ?_
    change b ∈ (SSet.horn.{u} (n + 2) 0).obj _
    rw [SSet.mem_horn_iff]
    intro hu
    rcases (hu.symm ▸ Set.mem_univ j : j ∈ Set.range (SSet.stdSimplex.asOrderHom b) ∪ {0}) with
      hj' | hj'
    · exact h hj'
    · exact hj hj'
  obtain ⟨i, hi⟩ := hsur 1 Fin.zero_ne_one.symm
  have hle : SSet.stdSimplex.asOrderHom b 0 ≤ (1 : Fin (n + 3)) :=
    ((SSet.stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le
  have hcases : SSet.stdSimplex.asOrderHom b 0 = 0 ∨ SSet.stdSimplex.asOrderHom b 0 = 1 := by
    have h := Fin.le_def.1 hle
    rw [Fin.val_one] at h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by rw [h, Fin.val_one]))
  rcases hcases with h | h
  · rw [← he, ← SSet.δ_naturality_apply] at h₀
    exact (congrArg (fun v => IsInitialOver p (σ₀.app _ v))
      (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by
        obtain rfl := Subsingleton.elim (α := Fin 1) l 0
        exact h.symm))).mp h₀
  · rw [← he, ← SSet.δ_naturality_apply] at h₁
    exact (congrArg (fun v => IsInitialOver p (σ₀.app _ v))
      (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by
        obtain rfl := Subsingleton.elim (α := Fin 1) l 0
        exact h.symm))).mp h₁

end InfinityCat

noncomputable section

namespace DerivedGeometry.Cotangent

open InfinityCat InfinityCat.HomInitial

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- The projection of pairs to their algebras is an inner fibration. -/
theorem innerFibration_toAlgebra : SSet.InnerFibration (animatedModules.toAlgebra k) := by
  have := mono_opIndexMap_zeroModule k
  have h₁ := innerFibration_fullSubcomplex_ι
    (Z := (ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u})
    {F | IsProductPreservingModule k (SSet.homOfVertex F)}
  have : SSet.InnerFibration (animatedModules.toAlgebra k ≫ animatedAlgebras.ι k) := by
    rw [toAlgebra_ι]
    exact ⟨MorphismProperty.comp_mem _ _ _ h₁.1 (SSet.mem_innerFibrations
      ((pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app
        SSet.infinityCategoryOfSpaces.{u}))⟩
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (fullSubcomplex _ _).ι)
  exact innerFibration_of_comp_mono _ (animatedAlgebras.ι k)

variable (k) in
/-- Animated algebras form a quasicategory. -/
theorem quasicategory_animatedAlgebras : SSet.Quasicategory (animatedAlgebras k) :=
  inferInstanceAs (SSet.Quasicategory (fullSubcomplex
    ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _ :
      SSet.{u + 1}))

/-- Connective modules over an animated algebra form a quasicategory. -/
theorem quasicategory_modulesOver (B : (animatedAlgebras k) _⦋0⦌) :
    SSet.Quasicategory (modulesOver B) := by
  have := innerFibration_toAlgebra (k := k)
  exact quasicategory_fibre _ B

/-- The zero module over an animated algebra. -/
def zeroObject (B : (animatedAlgebras k) _⦋0⦌) : (modulesOver B) _⦋0⦌ :=
  ⟨(zeroSection k).app _ B,
    (vertex_mem_fibre_iff _ _ _).2 (by
      rw [← NatTrans.comp_app_apply, zeroSection_toAlgebra]
      rfl)⟩

section homotopy

variable (h : opIndex (PolynomialModuleCat k) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
  opIndex (PolynomialModuleCat k))

/-- Restriction along the vertices of a homotopy of indices, as one map. -/
def restrictHomotopy :
    (Δ[1] : SSet.{u + 1}) ⊗ (ihom (opIndex (PolynomialModuleCat k))).obj
        SSet.infinityCategoryOfSpaces.{u} ⟶
      (ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
  curry ((α_ _ _ _).inv ≫ h ▷ _ ≫ (ihom.ev _).app _)

theorem endMap_restrictHomotopy (i : Fin 2) :
    endMap i _ ≫ restrictHomotopy h =
      (pre (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h)).app
        SSet.infinityCategoryOfSpaces.{u} := by
  refine uncurry_injective ?_
  rw [restrictHomotopy, uncurry_natural_left, uncurry_curry, uncurry_pre]
  have e : ∀ W : SSet.{u + 1}, opIndex (PolynomialModuleCat k) ◁ endMap i W ≫ (α_ _ _ _).inv =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ▷ W := fun W =>
    CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
      (by simp [HomInitial.endMap]) (by simp [HomInitial.endMap]))
      (by simp [HomInitial.endMap])
  rw [reassoc_of% e, comp_whiskerRight_assoc]

/-- A homotopy fixed on polynomial algebras does nothing to algebras. -/
theorem restrictHomotopy_pre_zeroModule
    (hh : opIndexMap (PolynomialModuleCat.zeroModule k) ▷ (Δ[1] : SSet.{u + 1}) ≫ h =
      fst _ _ ≫ opIndexMap (PolynomialModuleCat.zeroModule k)) :
    restrictHomotopy h ≫ (pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app _ =
      snd _ _ ≫ (pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app _ := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_pre, uncurry_natural_left, uncurry_pre,
    whisker_exchange_assoc, ← uncurry_eq, restrictHomotopy, uncurry_curry]
  have e : ∀ W : SSet.{u + 1}, (α_ (opIndex (PolynomialAlgebraCat k)) (Δ[1] : SSet.{u + 1}) W).inv ≫
      fst _ _ ▷ W = opIndex (PolynomialAlgebraCat k) ◁ snd _ _ := fun W =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hh,
    comp_whiskerRight_assoc, reassoc_of% e]

/-- A homotopy over the algebras does nothing to functors that forget the module. -/
theorem pre_algebraPart_restrictHomotopy
    (hh : h ≫ opIndexMap (algebraPart k) = fst _ _ ≫ opIndexMap (algebraPart k)) :
    Δ[1] ◁ (pre (opIndexMap (algebraPart k))).app SSet.infinityCategoryOfSpaces.{u} ≫
        restrictHomotopy h =
      snd _ _ ≫ (pre (opIndexMap (algebraPart k))).app SSet.infinityCategoryOfSpaces.{u} := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, restrictHomotopy, uncurry_curry, uncurry_natural_left, uncurry_pre,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, ← uncurry_eq, uncurry_pre,
    ← comp_whiskerRight_assoc, hh, comp_whiskerRight_assoc]
  have e : ∀ W : SSet.{u + 1}, (α_ (opIndex (PolynomialModuleCat k)) (Δ[1] : SSet.{u + 1}) W).inv ≫
      fst _ _ ▷ W = opIndex (PolynomialModuleCat k) ◁ snd _ _ := fun W =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [reassoc_of% e]

variable (hz : opIndexMap (PolynomialModuleCat.zeroModule k) ▷ (Δ[1] : SSet.{u + 1}) ≫ h =
    fst _ _ ≫ opIndexMap (PolynomialModuleCat.zeroModule k))
  (hv : ∀ i : Fin 2,
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h = 𝟙 _ ∨
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h =
        opIndexMap (algebraPart k) ≫ opIndexMap (PolynomialModuleCat.zeroModule k))

variable (B : (animatedAlgebras k) _⦋0⦌)

/-- The modules over an algebra among all functors. -/
def modulesOverInclusion : (modulesOver B : SSet.{u + 1}) ⟶
    (ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
  (fibre (animatedModules.toAlgebra k) B).ι ≫ animatedModules.ι k

instance : Mono (modulesOverInclusion B) := by
  have : Mono (animatedModules.ι k) := inferInstanceAs (Mono (fullSubcomplex _ _).ι)
  exact mono_comp _ _

theorem modulesOverInclusion_algebraPart :
    modulesOverInclusion B ≫ (pre (opIndexMap (algebraPart k) ≫
        opIndexMap (PolynomialModuleCat.zeroModule k))).app _ =
      SSet.const ((modulesOverInclusion B).app _ (zeroObject B)) := by
  rw [pre_map, NatTrans.comp_app, modulesOverInclusion, Category.assoc,
    ← reassoc_of% toAlgebra_ι, ← zeroSection_ι, reassoc_of% fibre_ι_comp, SSet.const_comp]
  rfl

include hz hv in
theorem exists_pairs_homotopy :
    ∃ H : (Δ[1] : SSet.{u + 1}) ⊗ animatedModules k ⟶ animatedModules k,
      H ≫ animatedModules.ι k = Δ[1] ◁ animatedModules.ι k ≫ restrictHomotopy h ∧
        H ≫ animatedModules.toAlgebra k = snd _ _ ≫ animatedModules.toAlgebra k := by
  let r := Δ[1] ◁ animatedModules.ι k ≫ restrictHomotopy h
  have hr : SSet.Subcomplex.range r ≤
      fullSubcomplex _ {F | IsProductPreservingModule k (SSet.homOfVertex F)} :=
    range_le_fullSubcomplex r fun c => by
      obtain ⟨i, v, rfl⟩ : ∃ i v, (endMap i (animatedModules k)).app _ v = c :=
        ⟨SSet.stdSimplex.obj₀Equiv c.1, c.2, Prod.ext (SSet.stdSimplex.ext _ _ fun j => by
          obtain rfl := Subsingleton.elim (α := Fin 1) j 0
          rfl) rfl⟩
      rw [← NatTrans.comp_app_apply,
        show endMap i (animatedModules k) ≫ r = animatedModules.ι k ≫ endMap i _ ≫
          restrictHomotopy h from rfl, endMap_restrictHomotopy]
      rcases hv i with e | e <;> rw [e]
      · rw [pre_id, NatTrans.id_app, Category.comp_id]
        exact (vertex_mem_fullSubcomplex_iff _).1 v.2
      · rw [show animatedModules.ι k ≫ (pre (opIndexMap (algebraPart k) ≫
            opIndexMap (PolynomialModuleCat.zeroModule k))).app _ =
          (animatedModules.toAlgebra k ≫ zeroSection k) ≫ animatedModules.ι k by
          rw [pre_map, NatTrans.comp_app, ← reassoc_of% toAlgebra_ι, ← zeroSection_ι,
            Category.assoc]]
        exact (vertex_mem_fullSubcomplex_iff _).1
          ((animatedModules.toAlgebra k ≫ zeroSection k).app _ v).2
  let m : (Δ[1] : SSet.{u + 1}) ⊗ animatedModules k ⟶ animatedModules k :=
    SSet.Subcomplex.lift r hr
  have hm : m ≫ animatedModules.ι k = r := SSet.Subcomplex.lift_ι _ _
  refine ⟨m, hm, ?_⟩
  rw [← cancel_mono (fullSubcomplex _ _).ι]
  change (m ≫ animatedModules.toAlgebra k) ≫ animatedAlgebras.ι k =
    (snd _ _ ≫ animatedModules.toAlgebra k) ≫ animatedAlgebras.ι k
  simp only [Category.assoc, toAlgebra_ι, reassoc_of% hm]
  rw [show r = Δ[1] ◁ animatedModules.ι k ≫ restrictHomotopy h from rfl, Category.assoc,
    restrictHomotopy_pre_zeroModule h hz, whiskerLeft_snd_assoc]

include hz hv in
theorem exists_fibre_homotopy :
    ∃ H : (Δ[1] : SSet.{u + 1}) ⊗ (modulesOver B : SSet.{u + 1}) ⟶ (modulesOver B : SSet.{u + 1}),
      H ≫ modulesOverInclusion B = Δ[1] ◁ modulesOverInclusion B ≫ restrictHomotopy h := by
  obtain ⟨K, hK, hKa⟩ := exists_pairs_homotopy h hz hv
  let m := Δ[1] ◁ (fibre (animatedModules.toAlgebra k) B).ι ≫ K
  have hmem : SSet.Subcomplex.range m ≤ fibre (animatedModules.toAlgebra k) B := by
    rintro d _ ⟨x, rfl⟩
    change (animatedModules.toAlgebra k).app d (m.app d x) ∈ (SSet.Subcomplex.ofSimplex B).obj d
    rw [← NatTrans.comp_app_apply, Category.assoc, hKa]
    exact x.2.2
  refine ⟨SSet.Subcomplex.lift m hmem, ?_⟩
  rw [modulesOverInclusion, ← Category.assoc, SSet.Subcomplex.lift_ι, Category.assoc, hK,
    MonoidalCategory.whiskerLeft_comp_assoc]

theorem restrictHomotopy_const_algebraPart
    (hh : h ≫ opIndexMap (algebraPart k) = fst _ _ ≫ opIndexMap (algebraPart k))
    (b : ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) :
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const
        (((pre (opIndexMap (algebraPart k))).app SSet.infinityCategoryOfSpaces.{u}).app _ b)) ≫
        restrictHomotopy h =
      SSet.const (((pre (opIndexMap (algebraPart k))).app
        SSet.infinityCategoryOfSpaces.{u}).app _ b) := by
  rw [← SSet.const_comp, ← Category.id_comp (𝟙 (Δ[1] : SSet.{u + 1})), ← lift_whiskerLeft_assoc,
    pre_algebraPart_restrictHomotopy h hh, lift_snd_assoc, SSet.const_comp]

theorem modulesOverInclusion_zeroObject :
    (modulesOverInclusion B).app _ (zeroObject B) =
      ((pre (opIndexMap (algebraPart k))).app SSet.infinityCategoryOfSpaces.{u}).app _
        ((animatedAlgebras.ι k).app _ B) := by
  rw [← NatTrans.comp_app_apply (animatedAlgebras.ι k), ← zeroSection_ι]
  rfl

theorem restrict_zeroObject
    (hh : h ≫ opIndexMap (algebraPart k) = fst _ _ ≫ opIndexMap (algebraPart k)) :
    lift (𝟙 Δ[1]) (SSet.const (zeroObject B)) ≫ Δ[1] ◁ modulesOverInclusion B ≫
        restrictHomotopy h =
      SSet.const ((modulesOverInclusion B).app _ (zeroObject B)) := by
  rw [lift_whiskerLeft_assoc, SSet.const_comp, modulesOverInclusion_zeroObject]
  exact restrictHomotopy_const_algebraPart h hh _

end homotopy

variable (k) in
/-- The natural map from a pair to the pair of its algebra with the zero module, on indices. -/
def algebraProjection : 𝟭 (PolynomialModuleCat k) ⟶ algebraPart k ⋙ PolynomialModuleCat.zeroModule k where
  app P := ⟨AlgHom.id k P.algebra.Ring, 0⟩
  naturality _ _ _ := PolynomialModuleCat.hom_ext ((AlgHom.id_comp _).trans (AlgHom.comp_id _).symm)
    (by
      ext i j
      first
        | exact i.elim0
        | exact j.elim0)

variable (k) in
/-- The homotopy from forgetting the module to the identity of pairs. -/
def projectionHomotopy : opIndex (PolynomialModuleCat k) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
    opIndex (PolynomialModuleCat k) :=
  InfinityCat.chainHomotopy (ComposableArrows.mk₁
    (Functor.whiskerLeft AsSmall.down
      (Functor.whiskerRight (NatTrans.op (algebraProjection k)) AsSmall.up)))

theorem projectionHomotopy_zero :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ projectionHomotopy k =
      opIndexMap (algebraPart k) ≫ opIndexMap (PolynomialModuleCat.zeroModule k) := by
  rw [projectionHomotopy, InfinityCat.chainHomotopy_vertex]
  rfl

theorem projectionHomotopy_one :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ projectionHomotopy k = 𝟙 _ := by
  rw [projectionHomotopy, InfinityCat.chainHomotopy_vertex]
  rfl

theorem exists_index_edge {C : Type} [Category.{u} C] (x : (opIndex C) _⦋1⦌ × (Δ[1] : SSet.{u + 1}) _⦋1⦌) :
    ∃ (R S : AsSmall.{u + 1} Cᵒᵖ) (g : R ⟶ S) (i j : Fin 2) (hij : i ≤ j),
      x = (ComposableArrows.mk₁ g, SSet.stdSimplex.edge 1 i j hij) := by
  obtain ⟨y, t⟩ := x
  obtain ⟨R, S, g, rfl⟩ := ComposableArrows.mk₁_surjective y
  exact ⟨R, S, g, SSet.stdSimplex.asOrderHom t 0, SSet.stdSimplex.asOrderHom t 1,
    (SSet.stdSimplex.asOrderHom t).monotone (Fin.zero_le _),
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)⟩

theorem homotopies_algebraPart :
    unitHomotopy k ≫ opIndexMap (algebraPart k) = fst _ _ ≫ opIndexMap (algebraPart k) ∧
      projectionHomotopy k ≫ opIndexMap (algebraPart k) =
        fst _ _ ≫ opIndexMap (algebraPart k) := by
  constructor <;>
  · refine InfinityCat.hom_ext_of_app_one fun e => ?_
    obtain ⟨R, S, g, i, j, hij, rfl⟩ := exists_index_edge e
    simp only [unitHomotopy, projectionHomotopy]
    refine (congrArg ((opIndexMap (algebraPart k)).app (op ⦋1⦌))
      (chainHomotopy_app_edge _ g i j hij)).trans ?_
    refine ((nerveMap_app_mk₁ _ _).trans ?_).trans (nerveMap_app_mk₁ _ g).symm
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact ComposableArrows.ext₁ rfl rfl (ULift.ext _ _ (Quiver.Hom.unop_inj
          (MvPolynomial.algHom_ext fun _ => rfl)))

theorem homotopies_zeroModule :
    opIndexMap (PolynomialModuleCat.zeroModule k) ▷ (Δ[1] : SSet.{u + 1}) ≫ unitHomotopy k =
        fst _ _ ≫ opIndexMap (PolynomialModuleCat.zeroModule k) ∧
      opIndexMap (PolynomialModuleCat.zeroModule k) ▷ (Δ[1] : SSet.{u + 1}) ≫ projectionHomotopy k =
        fst _ _ ≫ opIndexMap (PolynomialModuleCat.zeroModule k) := by
  constructor <;>
  · refine InfinityCat.hom_ext_of_app_one fun e => ?_
    obtain ⟨R, S, g, i, j, hij, rfl⟩ := exists_index_edge e
    simp only [unitHomotopy, projectionHomotopy]
    change (InfinityCat.chainHomotopy _).app (op ⦋1⦌)
      ((opIndexMap (PolynomialModuleCat.zeroModule k)).app _ (ComposableArrows.mk₁ g),
        SSet.stdSimplex.edge 1 i j hij) = _
    rw [show (opIndexMap (PolynomialModuleCat.zeroModule k)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
        ComposableArrows.mk₁ ((AsSmall.down ⋙ (PolynomialModuleCat.zeroModule k).op ⋙ AsSmall.up).map g)
      from nerveMap_app_mk₁ _ _, chainHomotopy_app_edge]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact ComposableArrows.ext₁ rfl rfl (ULift.ext _ _ (Quiver.Hom.unop_inj
          (PolynomialModuleCat.hom_ext (MvPolynomial.algHom_ext fun _ => rfl)
            (Matrix.ext fun a => a.elim0))))

variable (B : (animatedAlgebras k) _⦋0⦌)

/-- The zero module is strongly initial among the modules over an algebra. -/
theorem isStronglyInitial_zeroObject : IsStronglyInitial (zeroObject B) := by
  have := quasicategory_modulesOver B
  let h := projectionHomotopy k
  obtain ⟨H, hH⟩ := exists_fibre_homotopy h homotopies_zeroModule.2
    (fun i => by fin_cases i <;> [exact Or.inr projectionHomotopy_zero;
      exact Or.inl projectionHomotopy_one]) B
  have hend : ∀ i, endMap i _ ≫ Δ[1] ◁ modulesOverInclusion B ≫ restrictHomotopy h =
      modulesOverInclusion B ≫ endMap i _ ≫ restrictHomotopy h := fun _ => rfl
  refine isStronglyInitial_of_contraction H ?_ ?_ ?_ <;>
    rw [← cancel_mono (modulesOverInclusion B), Category.assoc, hH]
  · rw [hend, endMap_restrictHomotopy, projectionHomotopy_zero,
      modulesOverInclusion_algebraPart, SSet.const_comp]
  · rw [hend, endMap_restrictHomotopy, projectionHomotopy_one, pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]
  · rw [restrict_zeroObject h B homotopies_algebraPart.2, SSet.const_comp]

/-- The zero module is a zero vertex of the modules over an algebra. -/
theorem isZeroVertex_zeroObject :
    SSet.IsZeroVertex (modulesOver B : SSet.{u + 1}) (zeroObject B) := by
  have := quasicategory_modulesOver B
  refine ⟨(isStronglyInitial_zeroObject B).isHomInitial, ?_⟩
  let h := unitHomotopy k
  obtain ⟨H, hH⟩ := exists_fibre_homotopy h homotopies_zeroModule.1
    (fun i => by fin_cases i <;> [exact Or.inl (unitHomotopy_zero k);
      exact Or.inr (unitHomotopy_one k)]) B
  have hend : ∀ i, endMap i _ ≫ Δ[1] ◁ modulesOverInclusion B ≫ restrictHomotopy h =
      modulesOverInclusion B ≫ endMap i _ ≫ restrictHomotopy h := fun _ => rfl
  have e₀ : endMap 0 _ ≫ H = 𝟙 _ := by
    rw [← cancel_mono (modulesOverInclusion B), Category.assoc, hH, hend,
      endMap_restrictHomotopy, unitHomotopy_zero, pre_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp]
  have e₁ : endMap 1 _ ≫ H = SSet.const (zeroObject B) := by
    rw [← cancel_mono (modulesOverInclusion B), Category.assoc, hH, hend,
      endMap_restrictHomotopy, unitHomotopy_one, modulesOverInclusion_algebraPart,
      SSet.const_comp]
  have ez : lift (𝟙 Δ[1]) (SSet.const (zeroObject B)) ≫ H = SSet.const (zeroObject B) := by
    rw [← cancel_mono (modulesOverInclusion B), Category.assoc, hH,
      restrict_zeroObject h B homotopies_algebraPart.1, SSet.const_comp]
  refine isHomTerminal_of_transformation ((β_ _ _).hom ≫ H) (e₀) (e₁) ?_
  refine ⟨(SSet.Edge.InvStruct.invStructId (zeroObject B)).ofEq ?_⟩
  exact ((congrArg SSet.yonedaEquiv ez).trans (SSet.yonedaEquiv_const_one _)).symm

/-- The zero section is initial over the projection to algebras. -/
theorem isInitialOver_zeroSection :
    IsInitialOver (animatedModules.toAlgebra k) ((zeroSection k).app _ B) := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  let h := projectionHomotopy k
  obtain ⟨H, hH, hHa⟩ := exists_pairs_homotopy h homotopies_zeroModule.2
    (fun i => by fin_cases i <;> [exact Or.inr projectionHomotopy_zero;
      exact Or.inl projectionHomotopy_one])
  have hend : ∀ i, endMap i _ ≫ Δ[1] ◁ animatedModules.ι k ≫ restrictHomotopy h =
      animatedModules.ι k ≫ endMap i _ ≫ restrictHomotopy h := fun _ => rfl
  have : Mono (animatedModules.ι k) := inferInstanceAs (Mono (fullSubcomplex _ _).ι)
  have e₀ : endMap 0 _ ≫ H = animatedModules.toAlgebra k ≫ zeroSection k := by
    rw [← cancel_mono (animatedModules.ι k), Category.assoc, hH, hend, endMap_restrictHomotopy,
      projectionHomotopy_zero, pre_map, NatTrans.comp_app, ← reassoc_of% toAlgebra_ι,
      ← zeroSection_ι, Category.assoc]
  have e₁ : endMap 1 _ ≫ H = 𝟙 _ := by
    rw [← cancel_mono (animatedModules.ι k), Category.assoc, hH, hend, endMap_restrictHomotopy,
      projectionHomotopy_one, pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  have ez : lift (𝟙 Δ[1]) (SSet.const ((zeroSection k).app _ B)) ≫ H =
      SSet.const ((zeroSection k).app _ B) := by
    rw [← cancel_mono (animatedModules.ι k), Category.assoc, hH, lift_whiskerLeft_assoc,
      SSet.const_comp, show (animatedModules.ι k).app _ ((zeroSection k).app _ B) = _ from
        modulesOverInclusion_zeroObject B]
    exact (restrictHomotopy_const_algebraPart h homotopies_algebraPart.2 _).trans
      ((congrArg SSet.const (modulesOverInclusion_zeroObject B).symm).trans
        (SSet.const_comp _ _).symm)
  intro n σ τ hστ hσ
  have hA : ∀ b : (Δ[n + 1] : SSet.{u + 1}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : SSet.Subcomplex _).obj (op ⦋0⦌) :=
    fun b => by simp [SSet.boundary_obj_eq_univ]
  obtain ⟨l, hl, -, hlp⟩ := exists_lift_homotopy_zero (p := animatedModules.toAlgebra k)
    ∂Δ[n + 1] hA (Δ[1] ◁ σ ≫ H) (τ ≫ zeroSection k) (snd _ _ ≫ τ)
    (by
      change σ ≫ endMap 0 (animatedModules k) ≫ H = _
      rw [e₀, reassoc_of% hστ])
    (by rw [Category.assoc, hHa, whiskerLeft_snd_assoc, hστ, whiskerLeft_snd_assoc])
    (by rw [Category.assoc, zeroSection_toAlgebra, Category.comp_id, lift_snd_assoc,
      Category.id_comp])
    fun m b _ hb => by
      have hs : Function.Surjective (SSet.stdSimplex.asOrderHom b) := by
        by_contra h
        exact hb h
      obtain ⟨i, hi⟩ := hs 0
      rw [show (⟨(Δ[n + 1] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hA _⟩ :
          (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) = boundaryVertex n 0 from
        Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => le_antisymm
          (((SSet.stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _))]
      rw [lift_whiskerLeft_assoc, SSet.const_comp, hσ, ez, SSet.yonedaEquiv_const_one]
      exact isCoCartesianEdge_σ innerFibration_toAlgebra _
  refine ⟨endMap 1 _ ≫ l, ?_, ?_⟩
  · rw [show ∂Δ[n + 1].ι ≫ endMap 1 _ ≫ l =
      endMap 1 (∂Δ[n + 1] : SSet.{u + 1}) ≫ Δ[1] ◁ ∂Δ[n + 1].ι ≫ l from rfl, hl,
      show endMap 1 (∂Δ[n + 1] : SSet.{u + 1}) ≫ Δ[1] ◁ σ ≫ H =
        σ ≫ endMap 1 (animatedModules k) ≫ H from rfl, e₁, Category.comp_id]
  · rw [Category.assoc, hlp, lift_snd_assoc, Category.id_comp]

/-- The zero section takes every map of algebras to a coCartesian map of pairs. -/
theorem isCoCartesianEdge_zeroSection (g : (animatedAlgebras k) _⦋1⦌) :
    IsCoCartesianEdge (animatedModules.toAlgebra k) ((zeroSection k).app _ g) :=
  isCoCartesianEdge_of_isInitialOver
    (SSet.δ_naturality_apply (zeroSection k) 1 g ▸ isInitialOver_zeroSection _)
    (SSet.δ_naturality_apply (zeroSection k) 0 g ▸ isInitialOver_zeroSection _)

end DerivedGeometry.Cotangent
