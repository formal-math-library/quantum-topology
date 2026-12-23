import Canon.InfinityCat.CommutativeModules
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProduct
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.RelativeProductCones
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.SpecialFunctor
import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic
import Canon.Lemmas.FurtherNotions.MappingSpectrum.CorepresentedExact

/-!
# The commutative monoid in spaces of a commutative algebra

Let `q : V ⟶ N(Fin_*)` be a symmetric monoidal `∞`-category.  The space of maps out of the empty
family is a functor `e` on `V` that sends a family `(M₁, …, Mₙ)` to the product of the values at its
members.  So it sends a commutative algebra in `V` to a commutative monoid in spaces.

See more: Lurie, *Higher algebra*, Sections 2.1.1 and 2.4.1.

## Main results

* `ComplementaryLemmas.isProductCone_map_of_isRelativeProduct`: the values on a family are products.
* `ComplementaryLemmas.isSegalCommMonoid_of_isOperadMap`: the commutative monoid of an algebra.
* `ComplementaryLemmas.isSegalCommMonoid_commutativeAlgebras`: the values of the functor on algebras.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.DiscreteDiagram InfinityFoundations

noncomputable section

namespace ComplementaryLemmas

attribute [local instance] uliftCategory

section Base

/-- The maps `ρⁱ` out of `{*, 1, …, n}`, as a cone. -/
def rhoCone (n : ℕ) : WithInitial (Discrete (Fin n)) ⥤ FinPtd.{u} :=
  WithInitial.lift (Discrete.functor fun _ => FinPtd.of 1) (fun i => FinPtd.rho n i.as) (by
    rintro ⟨i⟩ ⟨j⟩ ⟨⟨h⟩⟩
    obtain rfl : i = j := h
    exact Category.comp_id _)

/-- The shape of a cone on `n` objects, with a new initial object. -/
abbrev RhoShape (n : ℕ) : Type u :=
  ULift.{u} (WithInitial (WithInitial (Discrete (Fin n))))

/-- The maps `ρⁱ` together with the maps out of `{*}`. -/
def rhoFunctor (n : ℕ) : RhoShape.{u} n ⥤ FinPtd.{u} :=
  ULift.downFunctor ⋙ WithInitial.lift (rhoCone n) (Z := FinPtd.of 0) (fun _ i => i.elim0)
    fun _ _ _ => funext fun i => i.elim0

variable {n : ℕ}

/-- A leg of the cone. -/
def rhoLeg (i : Fin n) : (⟨.of .star⟩ : RhoShape.{u} n) ⟶ ⟨.of (.of ⟨i⟩)⟩ :=
  (PUnit.unit : (WithInitial.star : WithInitial (Discrete (Fin n))) ⟶ .of ⟨i⟩)

/-- The cone is a product cone, unless it has one leg. -/
theorem nonempty_isLimit_rhoLeg (hn : n ≠ 1) : Nonempty (IsLimit
    (Fan.mk (⟨.of .star⟩ : RhoShape.{u} n) fun i : ULift.{u} (Fin n) => rhoLeg i.down)) := by
  refine (nonempty_isLimit_iff_bijective _).2 ?_
  rintro ⟨(⟨⟨j⟩⟩ | _) | _⟩
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by have := j.pos; omega)
    obtain ⟨i, hi⟩ := exists_ne j
    exact ⟨fun f => PEmpty.elim f, fun m => absurd (m ⟨i⟩).1.1.symm hi⟩
  · exact ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩
  · exact ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩

end Base

/-- Let `x₀` be an object of `V` over an initial object of `S`.  On a fibre product `V ×_S T`, where
`T` has an initial object over the same object of `S`, the space of maps out of `x₀` preserves
products. -/
theorem preservesProductCones_of_isPullback {V S T D : SSet.{w + 1}} [Quasicategory S]
    [Quasicategory T] {q : V ⟶ S} [InnerFibration q] {g : T ⟶ S} {a : D ⟶ V} {b : D ⟶ T}
    (sq : IsPullback a b q g) {x₀ : V _⦋0⦌} (hx₀ : IsStronglyInitial (q.app _ x₀)) {t₀ : T _⦋0⦌}
    (ht₀ : IsStronglyInitial t₀) (h₀ : q.app _ x₀ = g.app _ t₀)
    {e : V ⟶ kanComplexNerve.{w}}
    (he : IsClassifiedBySpaces (altSlice.forget (SSet.const x₀ : Δ[0] ⟶ V)) e) :
    PreservesProductCones (a ≫ e) := by
  have : InnerFibration b := ⟨MorphismProperty.of_isPullback (P := innerFibrations) sq
    (mem_innerFibrations q)⟩
  have : Quasicategory D := quasicategory_of_innerFibration b
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  let π := altSlice.forget (SSet.const x₀ : Δ[0] ⟶ V)
  have sq' := IsPullback.of_hasPullback π a
  obtain ⟨hid, hini⟩ := SatakeTheory.ClassifiedFibration.isStronglyInitial_id x₀
  have : InnerFibration π := (altSlice.leftFibrations_forget _).innerFibration
  have : InnerFibration (π ≫ q) := ⟨innerFibrations.comp_mem _ _ (mem_innerFibrations π)
    (mem_innerFibrations q)⟩
  have hov : IsInitialOver (π ≫ q) (altSliceUnder.id x₀) := hini.isInitialOver
    (by rw [NatTrans.comp_app_apply, hid]; exact hx₀)
  let z := SSet.yonedaEquiv ((sq'.paste_vert sq).lift (SSet.const (altSliceUnder.id x₀) : Δ[0] ⟶ _)
    (SSet.const t₀) (by
      rw [const_comp, const_comp, NatTrans.comp_app_apply, hid, h₀]))
  obtain ⟨z', -, hz'⟩ := FurtherNotions.MappingSpectrum.exists_isStronglyInitial_of_isClassifiedBySpaces
    (FurtherNotions.MappingSpectrum.isClassifiedBySpaces_comp he sq') (v := z)
    (isStronglyInitial_of_isPullback (sq'.paste_vert sq) (by
      rw [← SSet.yonedaEquiv_comp, IsPullback.lift_fst, yonedaEquiv_const]
      exact hov) (by
      rw [← SSet.yonedaEquiv_comp, IsPullback.lift_snd, yonedaEquiv_const]
      exact ht₀))
  have hL := FurtherNotions.MappingSpectrum.isLeftExact_of_isStronglyInitial (a ≫ e) hz'
  exact preservesProductCones_of_preservesFiniteProducts fun K _ _ p c hc => hL K p c hc

/-- Being a product depends only on the objects and on the edges. -/
theorem isProductCone_edgeFan_congr {C : SSet.{u}} {ι : Type} {x x' : C _⦋0⦌} {y y' : ι → C _⦋0⦌}
    {e : ∀ i, Edge x (y i)} {e' : ∀ i, Edge x' (y' i)} (hx : x' = x) (hy : ∀ i, y' i = y i)
    (he : ∀ i, (e' i).edge = (e i).edge) (h : IsProductCone (edgeFan e)) :
    IsProductCone (edgeFan e') := by
  subst hx
  obtain rfl : y' = y := funext hy
  obtain rfl : e' = e := funext fun i => SSet.Edge.ext (he i)
  exact h

/-- **The space of maps out of the empty family sends a family to a product.** -/
theorem isProductCone_map_of_isRelativeProduct {V : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
    [InnerFibration q] {x₀ : V _⦋0⦌} (hx₀ : q.app _ x₀ = NFin.pt 0) {e : V ⟶ kanComplexNerve.{w}}
    (he : IsClassifiedBySpaces (altSlice.forget (SSet.const x₀ : Δ[0] ⟶ V)) e) {n : ℕ}
    (hn : n ≠ 1) {x : V _⦋0⦌} (hx : q.app _ x = NFin.pt n) {y : Fin n → V _⦋0⦌}
    (ρ : ∀ i, Edge x (y i)) (hρ : ∀ i, q.app _ (ρ i).edge = (NFin.rho n i).edge)
    (hrel : IsRelativeProduct q x fun i => (ρ i).edge) :
    IsProductCone (edgeFan fun i => (ρ i).map e) := by
  let g : nerve (RhoShape.{w + 1} n) ⟶ NFin.{w + 1} := nerveMap (rhoFunctor n)
  have sq := IsPullback.of_hasPullback q g
  obtain ⟨hV, v₀, v₁, hv⟩ := exists_cone fun i : ULift.{w + 1} (Fin n) => ρ i.down
  obtain ⟨hT, t₀, t₁, ht⟩ := exists_cone fun i : ULift.{w + 1} (Fin n) =>
    nerve.edgeMk (rhoLeg.{w + 1} i.down)
  have hVT : hV ≫ q = hT ≫ g := cylinder_ext fun s => by
    refine SSet.yonedaEquiv.injective ?_
    rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    refine (congrArg (q.app _) (hv s)).trans ((hρ s.down).trans (Eq.trans ?_
      (congrArg (g.app _) (ht s)).symm))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let star : (nerve (RhoShape.{w + 1} n)) _⦋0⦌ := nerveEquiv.symm ⟨.of .star⟩
  have hstar : g.app _ star = NFin.pt n := ComposableArrows.ext₀ rfl
  let z := SSet.yonedaEquiv (sq.lift (SSet.const x : Δ[0] ⟶ V) (SSet.const star) (by
    rw [const_comp, const_comp, hx, hstar]))
  have hza : (pullback.fst q g).app _ z = x := by
    rw [← SSet.yonedaEquiv_comp, IsPullback.lift_fst, yonedaEquiv_const]
  have hzb : (pullback.snd q g).app _ z = star := by
    rw [← SSet.yonedaEquiv_comp, IsPullback.lift_snd, yonedaEquiv_const]
  let h := sq.lift hV hT hVT
  have h₀ : ι₀ ≫ h = SSet.const z := sq.hom_ext
    (by rw [Category.assoc, sq.lift_fst, v₀, const_comp, hza])
    (by rw [Category.assoc, sq.lift_snd, t₀, const_comp, hzb])
  have h₁ : ι₁ ≫ h = hom fun s => (ι₁ ≫ h).app _ s := DiscreteDiagram.hom_ext fun s =>
    (hom_app_zero (fun s => (ι₁ ≫ h).app _ s) s).symm
  have hab (i : ULift.{w + 1} (Fin n)) :
      (pullback.fst q g).app _ (MapEdge.component h h₀ h₁ i).edge = (ρ i.down).edge :=
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (by rw [Category.assoc, sq.lift_fst])).trans (hv i))
  obtain ⟨l⟩ := nonempty_isLimit_rhoLeg.{w + 1} hn
  obtain ⟨k, t, k₁, k₀, hk⟩ := exists_isFinalCone_nerve.{0, w + 1} l
  have hf : IsFinalCone h z := isFinalCone_of_isRelativeProduct sq h₀ h₁
    (by
      rw [sq.lift_snd, hzb]
      exact isFinalCone_of_isHomotopyProduct ht (isHomotopyProduct_nerve.{0, w + 1} l) k₁ k₀ hk)
    (by
      rw [hza]
      exact (congrArg (IsRelativeProduct q x) (funext fun i => hab ⟨i⟩)).mpr hrel)
  have : Quasicategory NFin.{w + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{w + 1}))
  have : InnerFibration (pullback.snd q g) := ⟨MorphismProperty.of_isPullback
    (P := innerFibrations) sq (mem_innerFibrations q)⟩
  have : Quasicategory (pullback q g) := quasicategory_of_innerFibration (pullback.snd q g)
  let y' (i : Fin n) : (pullback q g) _⦋0⦌ := (ι₁ ≫ h).app _ ⟨i⟩
  have h₁' : ι₁ ≫ h = hom fun s : ULift.{w + 1} (Fin n) => y' s.down := h₁
  let E (i : Fin n) : Edge z (y' i) := edgeAt h ⟨i⟩ (by rw [h₀, SSet.const_app_vertex]) rfl
  have hP := preservesProductCones_of_isPullback sq (x₀ := x₀)
    (t₀ := nerveEquiv.symm ⟨WithInitial.star⟩) (by
      rw [hx₀]
      exact fun m σ hσ => nerve_boundary_extension_of_isInitial (X := FinPtd.of.{w + 1} 0)
        (IsInitial.ofUniqueHom (fun _ i => i.elim0) fun _ _ => funext fun i => i.elim0) m σ hσ)
    (fun m σ hσ => nerve_boundary_extension_of_isInitial (X := (⟨.star⟩ : RhoShape.{w + 1} n))
        (IsInitial.ofUniqueHom (fun X => WithInitial.starInitial.to X.down) fun X f =>
          WithInitial.starInitial.hom_ext f _) m σ hσ)
    (hx₀.trans (ComposableArrows.ext₀ rfl)) he
  refine isProductCone_edgeFan_congr ?_ (fun i => ?_) (fun i => ?_)
    ((isProductCone_mapCone_edgeFan_iff E (pullback.fst q g ≫ e)).1 (hP _ _ _
      ((isProductCone_edgeFan_iff_isFinalCone (e := E) h₀ h₁' fun _ => rfl).2 hf)))
  · rw [NatTrans.comp_app_apply, hza]
  · rw [NatTrans.comp_app_apply, ← (ρ i).tgt_eq, ← ((E i).map (pullback.fst q g)).tgt_eq]
    exact congrArg (fun z => e.app _ (V.δ 0 z)) (hab ⟨i⟩).symm
  · exact congrArg (e.app _) (hab ⟨i⟩).symm

/-- **The commutative monoid of a commutative algebra.**  The space of maps out of the empty family
sends a commutative algebra in a symmetric monoidal `∞`-category to a commutative monoid in
spaces. -/
theorem isSegalCommMonoid_of_isOperadMap {V : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
    [hq : IsSymmetricMonoidal q] {x₀ : V _⦋0⦌} (hx₀ : q.app _ x₀ = NFin.pt 0)
    {e : V ⟶ kanComplexNerve.{w}}
    (he : IsClassifiedBySpaces (altSlice.forget (SSet.const x₀ : Δ[0] ⟶ V)) e)
    {t : nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⟶ NFin.{w + 1}}
    (ht : ∀ n : ℕ, t.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (SpecialFunctor.fin n))) =
      NFin.pt n)
    (htρ : ∀ n i, t.app _ (nerve.edgeMk (AsSmall.up.map (FinBasedSet.rho n i))).edge =
      (NFin.rho n i).edge) {F : NFin.{w + 1} ⟶ V} (hF : IsOperadMap (𝟙 NFin.{w + 1}) q F) :
    IsSegalCommMonoid (t ≫ F ≫ e) := by
  intro n
  have := hq.isCoCartesianFibration.1
  by_cases hn : n = 1
  · subst hn
    have h1 (i : Fin 1) : FinBasedSet.rho 1 i = 𝟙 _ := by
      refine InducedCategory.hom_ext (ObjectProperty.hom_ext _
        (Pointed.Hom.ext (funext fun j => ?_)))
      obtain _ | j := j
      · rfl
      · exact (if_pos (Subsingleton.elim j i)).trans (congrArg some (Subsingleton.elim 0 j))
    refine (isProductCone_iff_bijective _).2 fun K z => ?_
    have key (i : Fin 1) : (hoFunctor.map (constFunctor K _)).toFunctor.map
        ((segalDiagram (t ≫ F ≫ e)).map (FinBasedSet.rho 1 i)) = 𝟙 _ := by
      rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact ⟨fun f f' h => (Category.comp_id f).symm.trans ((congrArg (f ≫ ·) (key 0)).symm.trans
      ((congrFun h 0).trans ((congrArg (f' ≫ ·) (key 0)).trans (Category.comp_id f')))),
      fun m => ⟨m 0, funext fun i => by
        obtain rfl := Subsingleton.elim 0 i
        exact (congrArg (m 0 ≫ ·) (key 0)).trans (Category.comp_id _)⟩⟩
  · have hF₀ (z : NFin.{w + 1} _⦋0⦌) : q.app _ (F.app _ z) = z :=
      congrArg (fun φ => φ.app (op ⦋0⦌) z) hF.1
    have hF₁ (z) : q.app _ (F.app _ z) = z := congrArg (fun φ => φ.app (op ⦋1⦌) z) hF.1
    have h := isProductCone_map_of_isRelativeProduct hx₀ he hn
      ((hF₀ _).trans (ht n))
      (fun i => ((nerve.edgeMk (AsSmall.up.map (FinBasedSet.rho n i))).map t).map F)
      (fun i => (hF₁ _).trans (htρ n i))
      (Checks.SymmetricMonoidalOperad.isRelativeProduct n _ _ ((hF₀ _).trans (ht n))
        fun i => ⟨Edge.src_eq _, (hF₁ _).trans (htρ n i), (hF.2 _
          ⟨(congrArg NFin.IsInertEdge (htρ n i)).mpr (NFin.isInertEdge_rho n i),
            isCoCartesianEdge_id _⟩).2⟩)
    have h' := (isProductCone_iff_bijective _).1 h
    exact (isProductCone_iff_bijective _).2 h'

/-- **The commutative monoids of the commutative algebras**, where the empty family is the value at
`⟨0⟩` of an algebra `A`. -/
theorem isSegalCommMonoid_commutativeAlgebras {V : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
    [IsSymmetricMonoidal q] {A : (commutativeAlgebras q : SSet.{w + 1}) _⦋0⦌}
    {e : V ⟶ kanComplexNerve.{w}}
    (he : IsClassifiedBySpaces (altSlice.forget
      (SSet.const ((evalVertex V (NFin.pt 0)).app _ A.1) : Δ[0] ⟶ V)) e)
    {t : nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⟶ NFin.{w + 1}}
    (ht : ∀ n : ℕ, t.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (SpecialFunctor.fin n))) =
      NFin.pt n)
    (htρ : ∀ n i, t.app _ (nerve.edgeMk (AsSmall.up.map (FinBasedSet.rho n i))).edge =
      (NFin.rho n i).edge) (B : (commutativeAlgebras q : SSet.{w + 1}) _⦋0⦌) :
    IsSegalCommMonoid (homOfVertex (((MonoidalClosed.pre t).app _).app _
      (((ihom _).map e).app _ B.1))) := by
  have h (B : (commutativeAlgebras q : SSet.{w + 1}) _⦋0⦌) :
      B.1 = diagramVertex (algebraSection q B) :=
    ((homVertexEquiv _ _).apply_symm_apply B.1).symm.trans (homVertexEquiv_eq_yonedaEquiv _)
  rw [homOfVertex_pre_app_vertex, h B, ihom_map_app_diagramVertex, homOfVertex_diagramVertex_eq]
  refine isSegalCommMonoid_of_isOperadMap ?_ he ht htρ (isOperadMap_algebraSection q B)
  have h₁ := evalVertex_homVertexEquiv (algebraSection q A) (NFin.pt 0)
  rw [algebraSection, Equiv.apply_symm_apply] at h₁
  rw [h₁]
  exact congrArg (fun φ => φ.app _ (NFin.pt 0)) (isOperadMap_algebraSection q A).1

end ComplementaryLemmas

end
