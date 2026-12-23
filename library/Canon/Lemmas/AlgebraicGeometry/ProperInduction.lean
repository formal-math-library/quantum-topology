import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.Proper
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ChowLines

/-!
# Proper morphisms from closed immersions and projective lines

Over a Noetherian ring, a property of morphisms of separated schemes of finite type holds for
all proper morphisms as soon as it holds for closed immersions and for projections from products
with the projective line, is closed under composition, and descends along finite jointly
surjective families of proper morphisms which have it.  By Chow's lemma the integral components
of the source are covered by closed subschemes of products of projective lines over the target.

## Main results

* `AlgebraicGeometry.prop_of_isProper`.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A]

/-- The schemes over a ring that are separated and of finite type. -/
abbrev IsSeparatedFiniteType : ObjectProperty (Over (Spec (CommRingCat.of A))) :=
  fun X => IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

/-- A proper morphism into a separated scheme of finite type has such a source. -/
theorem IsSeparatedFiniteType.of_isProper {X Y : Over (Spec (CommRingCat.of A))} (f : X ⟶ Y)
    [IsProper f.left] (hY : IsSeparatedFiniteType Y) : IsSeparatedFiniteType X := by
  obtain ⟨_, _, _⟩ := hY
  rw [IsSeparatedFiniteType, ← Over.w f]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The projection from the product with a scheme over the ring. -/
abbrev productProjection (X : Over (Spec (CommRingCat.of A))) {Q : Scheme.{u}}
    (t : Q ⟶ Spec (CommRingCat.of A)) : Over.mk (pullback.fst X.hom t ≫ X.hom) ⟶ X :=
  Over.homMk (pullback.fst X.hom t) rfl

instance (X : Over (Spec (CommRingCat.of A))) {Q : Scheme.{u}}
    (t : Q ⟶ Spec (CommRingCat.of A)) [IsProper t] : IsProper (productProjection X t).left :=
  inferInstanceAs (IsProper (pullback.fst X.hom t))

/-- The product with a product is the iterated product, compatibly with the projections. -/
theorem exists_iso_pullback_assoc {S U Q R : Scheme.{u}} (a : U ⟶ S) (q : Q ⟶ S) (r : R ⟶ S) :
    ∃ e : pullback a (pullback.fst q r ≫ q) ≅ pullback (pullback.fst a q ≫ a) r,
      e.hom ≫ pullback.fst (pullback.fst a q ≫ a) r ≫ pullback.fst a q =
        pullback.fst a (pullback.fst q r ≫ q) := by
  let fwd : pullback a (pullback.fst q r ≫ q) ⟶ pullback (pullback.fst a q ≫ a) r :=
    pullback.lift (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst q r)
        (pullback.condition.trans (Category.assoc _ _ _).symm))
      (pullback.snd _ _ ≫ pullback.snd q r)
      (by
        rw [pullback.lift_fst_assoc]
        exact pullback.condition.trans ((congrArg (_ ≫ ·) pullback.condition).trans
          (Category.assoc _ _ _).symm))
  let back : pullback (pullback.fst a q ≫ a) r ⟶ pullback a (pullback.fst q r ≫ q) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst a q)
      (pullback.lift (pullback.fst _ _ ≫ pullback.snd a q) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans
          pullback.condition)))
      (by
        rw [pullback.lift_fst_assoc]
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
          (Category.assoc _ _ _).symm))
  refine ⟨⟨fwd, back, ?_, ?_⟩, ?_⟩
  · ext <;> simp only [fwd, back, Category.assoc, Category.id_comp, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc]
  · ext <;> simp only [fwd, back, Category.assoc, Category.id_comp, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_snd_assoc]
  · simp only [fwd, pullback.lift_fst, pullback.lift_fst_assoc]

/-- **Proper morphisms from closed immersions and lines**: over a Noetherian ring a property of
morphisms of separated schemes of finite type which holds for closed immersions and projections
from products with the projective line, composes and descends along finite jointly surjective
proper families holds for all proper morphisms. -/
theorem prop_of_isProper [IsNoetherianRing A]
    (W : MorphismProperty (Over (Spec (CommRingCat.of A))))
    (hclosed : ∀ {X Y : Over (Spec (CommRingCat.of A))} (f : X ⟶ Y), IsSeparatedFiniteType Y →
      IsClosedImmersion f.left → W f)
    (hline : ∀ X : Over (Spec (CommRingCat.of A)), IsSeparatedFiniteType X →
      W (productProjection X (projectiveLine A).hom))
    (hcomp : ∀ {X Y Z : Over (Spec (CommRingCat.of A))} (f : X ⟶ Y) (g : Y ⟶ Z),
      IsSeparatedFiniteType Z → IsProper f.left → IsProper g.left → W f → W g → W (f ≫ g))
    (hdesc : ∀ {X Y : Over (Spec (CommRingCat.of A))} (f : X ⟶ Y), IsSeparatedFiniteType Y →
      IsProper f.left → ∀ (ι : Type u) (_ : Finite ι)
        (Z : ι → Over (Spec (CommRingCat.of A))) (g : ∀ i, Z i ⟶ X),
        (∀ x : X.left, ∃ i z, (g i).left z = x) → (∀ i, IsProper (g i).left) →
          (∀ i, W (g i)) → (∀ i, W (g i ≫ f)) → W f)
    {X Y : Over (Spec (CommRingCat.of A))} (f : X ⟶ Y) (hY : IsSeparatedFiniteType Y)
    [IsProper f.left] : W f := by
  let C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (CommRingCat.of A)) → Prop := fun Q t =>
    IsProper t ∧ ∀ U, IsSeparatedFiniteType U → W (productProjection U t)
  have hCline : C (projectiveLine A).hom := ⟨inferInstance, hline⟩
  have hCprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (CommRingCat.of A))
      (r : R ⟶ Spec (CommRingCat.of A)), C q → C r → C (pullback.fst q r ≫ q) := by
    intro Q R q r ⟨_, hq⟩ ⟨_, hr⟩
    refine ⟨inferInstance, fun U hU => ?_⟩
    let UQ := Over.mk (pullback.fst U.hom q ≫ U.hom)
    have hUQ : IsSeparatedFiniteType UQ := .of_isProper (productProjection U q) hU
    obtain ⟨φ, hφ⟩ := exists_iso_pullback_assoc U.hom q r
    let e : Over.mk (pullback.fst U.hom (pullback.fst q r ≫ q) ≫ U.hom) ⟶
        Over.mk (pullback.fst UQ.hom r ≫ UQ.hom) :=
      Over.homMk φ.hom (by simpa [UQ] using congrArg (· ≫ U.hom) hφ)
    have h₃ : IsClosedImmersion e.left := inferInstanceAs (IsClosedImmersion φ.hom)
    rw [show productProjection U (pullback.fst q r ≫ q) =
        e ≫ productProjection UQ r ≫ productProjection U q from Over.OverMorphism.ext hφ.symm]
    exact hcomp e _ hU inferInstance (inferInstanceAs
        (IsProper (pullback.fst UQ.hom r ≫ pullback.fst U.hom q)))
      (hclosed e (.of_isProper (productProjection UQ r) hUQ) h₃)
      (hcomp _ _ hU inferInstance inferInstance (hr _ hUQ) (hq U hU))
  obtain ⟨_, _, _⟩ := id hY
  obtain ⟨_, _, _⟩ := IsSeparatedFiniteType.of_isProper f hY
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  obtain ⟨ι, _, Z, z, _, _, hz⟩ := GLCoherent.exists_integral_cover X.left
  choose Q t Z' π h U hC ht hZ' hπ hsurj hU hiso hh hhm hfst using fun i =>
    exists_chow_lineProduct Y.hom f.left C hCline hCprod (z i)
  let g : ∀ i, Over.mk ((π i ≫ z i) ≫ X.hom) ⟶ X := fun i => Over.homMk (π i ≫ z i) rfl
  have hproj : ∀ {V : Over (Spec (CommRingCat.of A))}, IsSeparatedFiniteType V → ∀ i,
      W (productProjection V (t i)) := fun hV i => (hC i).2 _ hV
  refine hdesc f hY ‹_› ι ‹_› (fun i => Over.mk ((π i ≫ z i) ≫ X.hom)) g (fun x => ?_)
    (fun i => inferInstanceAs (IsProper (π i ≫ z i))) (fun i => ?_) fun i => ?_
  · obtain ⟨i, w, hw⟩ := hz x
    obtain ⟨w', rfl⟩ := (hsurj i).surj w
    exact ⟨i, w', hw⟩
  · have hX : IsSeparatedFiniteType X := .of_isProper f hY
    have hXQ : IsSeparatedFiniteType (Over.mk (pullback.fst X.hom (t i) ≫ X.hom)) :=
      .of_isProper (productProjection X (t i)) hX
    let a : pullback (f.left ≫ Y.hom) (t i) ⟶ pullback X.hom (t i) :=
      pullback.map _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hge : (h i ≫ a) ≫ pullback.fst X.hom (t i) = π i ≫ z i := by
      rw [Category.assoc, pullback.lift_fst, Category.comp_id, hfst]
    let e : Over.mk ((π i ≫ z i) ≫ X.hom) ⟶ Over.mk (pullback.fst X.hom (t i) ≫ X.hom) :=
      Over.homMk (h i ≫ a) (by simp [← hge])
    rw [show g i = e ≫ productProjection X (t i) from Over.OverMorphism.ext hge.symm]
    exact hcomp e _ hX (inferInstanceAs (IsProper (h i ≫ a))) inferInstance
      (hclosed e hXQ (inferInstanceAs (IsClosedImmersion (h i ≫ a)))) (hproj hX i)
  · have hYQ : IsSeparatedFiniteType (Over.mk (pullback.fst Y.hom (t i) ≫ Y.hom)) :=
      .of_isProper (productProjection Y (t i)) hY
    let m : pullback (f.left ≫ Y.hom) (t i) ⟶ pullback Y.hom (t i) :=
      pullback.map _ _ _ _ f.left (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hge : (h i ≫ m) ≫ pullback.fst Y.hom (t i) = (π i ≫ z i) ≫ f.left := by
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hfst]
    let e : Over.mk ((π i ≫ z i) ≫ X.hom) ⟶ Over.mk (pullback.fst Y.hom (t i) ≫ Y.hom) :=
      Over.homMk (h i ≫ m) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom) hge).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f)))))
    rw [show g i ≫ f = e ≫ productProjection Y (t i) from Over.OverMorphism.ext hge.symm]
    exact hcomp e _ hY (inferInstanceAs (IsProper (h i ≫ m))) inferInstance
      (hclosed e hYQ (hhm i)) (hproj hY i)

end AlgebraicGeometry

end
