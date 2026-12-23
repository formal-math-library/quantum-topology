import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.ZariskiOpen
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NerveEdges
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Open subfunctors in de Rham prestacks

An injective natural transformation of functors of points induces a monomorphism of de Rham
prestacks, onto the full simplicial subset of the points in its image; fibre products of such
transformations go to fibre products.  When the image is open in the sense that over every reduced
algebra it is cut out of each point by an open subset of the spectrum, it is a Zariski open
subprestack, as an algebra and its reduced quotient have the same spectrum.

## Main definitions

* `DerivedGeometry.deRhamImage α`: the points of a de Rham prestack in the image of `α`.

## Main results

* `DerivedGeometry.mono_deRhamMap_ofFunctorMap`, `DerivedGeometry.range_deRhamMap_ofFunctorMap`
* `DerivedGeometry.isPullback_deRhamMap_ofFunctorMap`
* `DerivedGeometry.isZariskiOpen_deRhamImage`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {F F' F₁ F₂ : CommAlgCat.{u} k ⥤ Type u}

/-- The chain of points on ordinary algebras of a chain of points of a de Rham prestack. -/
abbrev deRhamPoints (X : ClassicalPrestack k) : (ClassicalPrestack.deRham X).points ⟶ X.points :=
  (fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _

/-- The point on an ordinary algebra of a point of a de Rham prestack. -/
abbrev deRhamPointAt (F : CommAlgCat.{u} k ⥤ Type u)
    (v : (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F)).points _⦋0⦌) : F.Elements :=
  nerveEquiv ((deRhamPoints (ClassicalPrestack.ofFunctor F)).app _ v)

/-- The points of a de Rham prestack in the image of a natural transformation. -/
def deRhamImage (α : F ⟶ F') :
    Set ((ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F')).points _⦋0⦌) :=
  {v | ∃ a, α.app (deRhamPointAt F' v).1 a = (deRhamPointAt F' v).2}

variable (α : F ⟶ F')

/-- The morphism of algebras of a morphism of elements between equal elements. -/
theorem elements_conj_val {s t s' t' : F.Elements} (hs : s = s') (ht : t' = t) (g : s' ⟶ t') :
    (eqToHom hs ≫ g ≫ eqToHom ht).1 =
      eqToHom (congrArg Sigma.fst hs) ≫ g.1 ≫ eqToHom (congrArg Sigma.fst ht) := by
  subst hs ht
  simp

/-- Chains of elements with the same image under an injective natural transformation are
equal. -/
theorem eq_of_comp_elementsMap (hα : ∀ R, Function.Injective (α.app R)) {J : Type*} [Category J]
    (σ σ' : J ⥤ F.Elements)
    (h : σ ⋙ CategoryOfElements.map α = σ' ⋙ CategoryOfElements.map α) : σ = σ' := by
  have inj : ∀ s t : F.Elements,
      (CategoryOfElements.map α).obj s = (CategoryOfElements.map α).obj t → s = t := by
    rintro ⟨R, a⟩ ⟨S, b⟩ e
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 e
    exact congrArg (Sigma.mk R) (hα R (eq_of_heq e'))
  refine CategoryTheory.Functor.ext (fun i ↦ inj _ _ (Functor.congr_obj h i))
    fun i j f ↦ CategoryOfElements.ext F _ _ ?_
  refine Eq.trans ?_ (elements_conj_val _ _ _).symm
  exact (congrArg Subtype.val (Functor.congr_hom h f)).trans (elements_conj_val _ _ _)

/-- An injective natural transformation induces a monomorphism of de Rham prestacks. -/
theorem mono_deRhamMap_ofFunctorMap (hα : ∀ R, Function.Injective (α.app R)) :
    Mono (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α)).hom.left := by
  have : ∀ n, Mono ((ClassicalPrestack.deRhamMap
      (ClassicalPrestack.ofFunctorMap α)).hom.left.app n) := fun n ↦ by
    refine (CategoryTheory.mono_iff_injective _).2 fun z z' h ↦ Subtype.ext (Prod.ext ?_ ?_)
    · exact eq_of_comp_elementsMap α hα _ _ (congrArg (fun w ↦ w.1.1) h :)
    · exact (congrArg (fun w ↦ w.1.2) h :)
  exact NatTrans.mono_of_mono_app _

/-- The image of an injective natural transformation is the full simplicial subset on the points
in its image. -/
theorem range_deRhamMap_ofFunctorMap (hα : ∀ R, Function.Injective (α.app R)) :
    SSet.Subcomplex.range (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.ofFunctorMap α)).hom.left =
      InfinityCat.fullSubcomplex _ (deRhamImage α) := by
  refine le_antisymm ?_ fun n z hz ↦ ?_
  · rintro n _ ⟨w, rfl⟩ v
    exact ⟨(w.1.1.obj (v.toOrderHom 0)).2, rfl⟩
  · let σ : ComposableArrows F'.Elements n.unop.len := z.1.1
    have hex : ∀ i : Fin (n.unop.len + 1), ∃ a, α.app (σ.obj i).1 a = (σ.obj i).2 := fun i ↦
      hz (SimplexCategory.const ⦋0⦌ n.unop i)
    choose a ha using hex
    let τ : ComposableArrows F.Elements n.unop.len :=
      { obj := fun i ↦ ⟨(σ.obj i).1, a i⟩
        map := fun {i j} f ↦ CategoryOfElements.homMk _ _ (σ.map f).1 <| hα _ <| by
          rw [NatTrans.naturality_apply, ha, ha]
          exact (σ.map f).2
        map_id := fun i ↦ CategoryOfElements.ext F _ _ <| by
          change (σ.map (𝟙 i)).1 = _
          rw [σ.map_id]
          rfl
        map_comp := fun f g ↦ CategoryOfElements.ext F _ _ <| by
          change (σ.map (f ≫ g)).1 = _
          rw [σ.map_comp]
          rfl }
    have hτ : τ ⋙ CategoryOfElements.map α = σ :=
      CategoryTheory.Functor.ext (fun i ↦ congrArg (Sigma.mk (σ.obj i).1) (ha i))
        fun i j f ↦ CategoryOfElements.ext F' _ _ (by
          refine Eq.trans ?_ (elements_conj_val _ _ _).symm
          change (σ.map f).1 = 𝟙 _ ≫ (σ.map f).1 ≫ 𝟙 _
          simp)
    have hmem : (ClassicalPrestack.ofFunctor F).pointsProjection.app n τ =
        (animatedAlgebras.reducedPiZero k).app n z.1.2 := by
      refine Eq.trans ?_ z.2
      change τ ⋙ CategoryOfElements.π F = σ ⋙ CategoryOfElements.π F'
      rw [← hτ]
      rfl
    exact ⟨⟨(τ, z.1.2), hmem⟩, Subtype.ext (Prod.ext hτ rfl)⟩

/-- A fibre product of injective natural transformations goes to a fibre product of de Rham
prestacks. -/
theorem isPullback_deRhamMap_ofFunctorMap {β₁ : F ⟶ F₁} {β₂ : F ⟶ F₂} {α₁ : F₁ ⟶ F'}
    {α₂ : F₂ ⟶ F'} (w : β₁ ≫ α₁ = β₂ ≫ α₂) (hβ : ∀ R, Function.Injective (β₁.app R))
    (h₁ : ∀ R, Function.Injective (α₁.app R)) (h₂ : ∀ R, Function.Injective (α₂.app R))
    (hex : ∀ R a b, α₁.app R a = α₂.app R b → ∃ c, β₁.app R c = a ∧ β₂.app R c = b) :
    IsPullback (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap β₁)).hom.left
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap β₂)).hom.left
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α₁)).hom.left
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α₂)).hom.left := by
  have e₁ : (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap β₁)).hom.left ≫
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α₁)).hom.left =
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap (β₁ ≫ α₁))).hom.left := rfl
  have e₂ : (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap β₂)).hom.left ≫
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α₂)).hom.left =
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap (β₂ ≫ α₂))).hom.left := rfl
  have wm : (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap β₁)).hom.left ≫
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α₁)).hom.left =
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap β₂)).hom.left ≫
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α₂)).hom.left := by
    rw [e₁, e₂, w]
  have := mono_deRhamMap_ofFunctorMap α₁ h₁
  have := mono_deRhamMap_ofFunctorMap α₂ h₂
  have := mono_deRhamMap_ofFunctorMap β₁ hβ
  have h₀ : ∀ R, Function.Injective ((β₁ ≫ α₁).app R) := fun R ↦ (h₁ R).comp (hβ R)
  have := mono_deRhamMap_ofFunctorMap _ h₀
  refine IsPullback.mk' wm (fun Z a b e _ ↦ (cancel_mono _).1 e) fun Z p q hpq ↦ ?_
  let c₀ := (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap (β₁ ≫ α₁))).hom.left
  let r := p ≫ (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α₁)).hom.left
  have hr : SSet.Subcomplex.range r ≤ SSet.Subcomplex.range c₀ := by
    rw [range_deRhamMap_ofFunctorMap _ h₀]
    rintro n _ ⟨z, rfl⟩ v
    have m₁ := (range_deRhamMap_ofFunctorMap α₁ h₁).le n ⟨p.app n z, rfl⟩ v
    have m₂ := (range_deRhamMap_ofFunctorMap α₂ h₂).le n ⟨q.app n z, rfl⟩ v
    have m₂' : (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F')).points.map v.op
        (r.app n z) ∈ deRhamImage α₂ := by
      rw [show r = q ≫ _ from hpq]
      exact m₂
    obtain ⟨a, ha⟩ := (m₁ : (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F')).points.map
      v.op (r.app n z) ∈ deRhamImage α₁)
    obtain ⟨b, hb⟩ := m₂'
    obtain ⟨c, hc, -⟩ := hex _ a b (ha.trans hb.symm)
    exact ⟨c, (congrArg (α₁.app _) hc).trans ha⟩
  let l := SSet.Subcomplex.lift r hr ≫ inv (SSet.Subcomplex.toRange c₀)
  have hl : l ≫ c₀ = r := by
    rw [Category.assoc, show inv (SSet.Subcomplex.toRange c₀) ≫ c₀ = _ from
      (IsIso.inv_comp_eq _).2 (SSet.Subcomplex.toRange_ι c₀).symm, SSet.Subcomplex.lift_ι]
  refine ⟨l,
    (cancel_mono (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α₁)).hom.left).1
      ((Category.assoc _ _ _).trans hl),
    (cancel_mono (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α₂)).hom.left).1 ?_⟩
  rw [Category.assoc, ← wm]
  exact hl.trans hpq

/-- Equal maps to a nerve give the same arrows. -/
theorem homEquiv_map_congr {C : Type (u + 1)} [Category.{u} C] {S : SSet.{u + 1}}
    {G G' : S ⟶ nerve C} (h : G = G') {x y : S _⦋0⦌} (e : SSet.Edge x y) :
    nerve.homEquiv (e.map G) = eqToHom (by rw [h]) ≫ nerve.homEquiv (e.map G') ≫
      eqToHom (by rw [h]) := by
  subst h
  simp

/-- The spectrum of the reduced quotient is that of the algebra, compatibly with maps. -/
theorem exists_open_reduction {R : CommAlgCat.{u} k}
    (V : TopologicalSpace.Opens
      (PrimeSpectrum ((CommAlgCat.nilradicalReduction k).obj R : CommAlgCat.{u} k))) :
    ∃ W : TopologicalSpace.Opens (PrimeSpectrum R), ∀ {S : CommAlgCat.{u} k} (φ : R ⟶ S),
      Set.range (PrimeSpectrum.comap ((CommAlgCat.nilradicalReduction k).map φ).hom.toRingHom) ⊆
          (V : Set _) ↔ Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ⊆ (W : Set _) := by
  let q (T : CommAlgCat.{u} k) := ((CommAlgCat.toReduction k).app T).hom.toRingHom
  have hq : ∀ T, Function.Surjective (q T) := fun T ↦ Ideal.Quotient.mk_surjective
  have hs : ∀ T, Function.Surjective (PrimeSpectrum.comap (q T)) := fun T ↦ by
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _ (hq T),
      show RingHom.ker (q T) = nilradical T from Ideal.mk_ker]
    exact (PrimeSpectrum.zeroLocus_eq_univ_iff _).2 fun _ hx ↦ hx
  have hi : ∀ T, Function.Injective (PrimeSpectrum.comap (q T)) := fun T ↦
    PrimeSpectrum.comap_injective_of_surjective _ (hq T)
  refine ⟨⟨(PrimeSpectrum.comap (q R) '' (V : Set _)ᶜ)ᶜ,
    ((PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ (hq R)).isClosedMap _
      V.isOpen.isClosed_compl).isOpen_compl⟩, fun {S} φ ↦ ?_⟩
  have sq : ∀ p, PrimeSpectrum.comap φ.hom.toRingHom (PrimeSpectrum.comap (q S) p) =
      PrimeSpectrum.comap (q R) (PrimeSpectrum.comap
        ((CommAlgCat.nilradicalReduction k).map φ).hom.toRingHom p) := fun p ↦ by
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    exact congrArg (fun f : R ⟶ (CommAlgCat.nilradicalReduction k).obj S ↦
      PrimeSpectrum.comap f.hom.toRingHom p) ((CommAlgCat.toReduction k).naturality φ)
  constructor
  · rintro h _ ⟨p, rfl⟩ ⟨r, hr, e⟩
    obtain ⟨p, rfl⟩ := hs S p
    rw [sq] at e
    exact hr (hi R e ▸ h ⟨p, rfl⟩)
  · rintro h _ ⟨p, rfl⟩
    by_contra hp
    exact h ⟨_, rfl⟩ ⟨_, hp, (sq p).symm⟩

/-- The nerve of a functor has its values at the vertices. -/
theorem nerveEquiv_nerveMap_app {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (Φ : C ⥤ D)
    (z : (nerve C) _⦋0⦌) : nerveEquiv ((nerveMap Φ).app _ z) = Φ.obj (nerveEquiv z) :=
  rfl

/-- The algebra of a point of a de Rham prestack is the reduced quotient of the components. -/
theorem deRhamPointAt_fst (F : CommAlgCat.{u} k ⥤ Type u)
    (v : (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F)).points _⦋0⦌) :
    (deRhamPointAt F v).1 = (CommAlgCat.nilradicalReduction k).obj
      (pointRing (animatedAlgebras.piZero k)
        (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F)).proj v) :=
  (nerveEquiv_nerveMap_app (CategoryOfElements.π F) _).symm.trans
    ((congrArg nerveEquiv v.2).trans
      (nerveEquiv_nerveMap_app (CommAlgCat.nilradicalReduction k) _))

/-- An open image is a Zariski open subprestack of the de Rham prestack. -/
theorem isZariskiOpen_deRhamImage
    (hopen : ∀ (R : CommAlgCat.{u} k), IsReduced R → ∀ p : F'.obj R,
      ∃ V : TopologicalSpace.Opens (PrimeSpectrum R), ∀ {S : CommAlgCat.{u} k} (g : R ⟶ S),
        IsReduced S → (
          (∃ a, α.app S a = F'.map g p) ↔
            Set.range (PrimeSpectrum.comap g.hom.toRingHom) ⊆ (V : Set _))) :
    IsZariskiOpen (animatedAlgebras.piZero k)
      (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F')).proj (deRhamImage α) := by
  intro x
  let P := deRhamPoints (ClassicalPrestack.ofFunctor F')
  let pr := (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F')).proj
  have hG : P ≫ (ClassicalPrestack.ofFunctor F').pointsProjection =
      (pr ≫ animatedAlgebras.piZero k) ≫ nerveMap (CommAlgCat.nilradicalReduction k) := by
    ext d ⟨z, hz⟩
    exact hz
  let R := pointRing (animatedAlgebras.piZero k) pr x
  have hx : (deRhamPointAt F' x).1 = (CommAlgCat.nilradicalReduction k).obj R :=
    deRhamPointAt_fst F' x
  have hred : ∀ T : CommAlgCat.{u} k, IsReduced ((CommAlgCat.nilradicalReduction k).obj T) :=
    fun T ↦ (Ideal.isRadical_iff_quotient_reduced (nilradical T)).1 (Ideal.radical_isRadical _)
  obtain ⟨W₀, hW₀⟩ := hopen ((CommAlgCat.nilradicalReduction k).obj R) (hred R)
    (F'.map (eqToHom hx) (deRhamPointAt F' x).2)
  obtain ⟨W, hW⟩ := exists_open_reduction W₀
  refine ⟨W, fun y e ↦ ?_⟩
  let φ := pointMap (animatedAlgebras.piZero k) pr e
  have hy : (deRhamPointAt F' y).1 = (CommAlgCat.nilradicalReduction k).obj
      (pointRing (animatedAlgebras.piZero k) pr y) :=
    deRhamPointAt_fst F' y
  let f : deRhamPointAt F' x ⟶ deRhamPointAt F' y := nerve.homEquiv (e.map P)
  have hf : f.1 = eqToHom hx ≫ (CommAlgCat.nilradicalReduction k).map φ ≫ eqToHom hy.symm := by
    have h₁ : nerve.homEquiv (e.map (P ≫ (ClassicalPrestack.ofFunctor F').pointsProjection)) =
        f.1 := InfinityCat.homEquiv_map_nerveMap (CategoryOfElements.π F') (e.map P)
    have h₂ : nerve.homEquiv (e.map ((pr ≫ animatedAlgebras.piZero k) ≫
        nerveMap (CommAlgCat.nilradicalReduction k))) =
        (CommAlgCat.nilradicalReduction k).map φ :=
      InfinityCat.homEquiv_map_nerveMap (CommAlgCat.nilradicalReduction k)
        (e.map (pr ≫ animatedAlgebras.piZero k))
    rw [← h₁, ← h₂]
    exact homEquiv_map_congr hG e
  rw [← hW φ, ← hW₀ _ (hred _)]
  have key : ∀ {T : CommAlgCat.{u} k} (ht : (deRhamPointAt F' y).1 = T),
      (∃ a, α.app (deRhamPointAt F' y).1 a = (deRhamPointAt F' y).2) ↔
        ∃ a, α.app T a = F'.map (eqToHom ht) (deRhamPointAt F' y).2 := by
    intro T ht
    subst ht
    simp
  refine (key hy).trans (Iff.of_eq ?_)
  congr 1
  funext a
  congr 1
  rw [← f.2, hf, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  simp

end DerivedGeometry
