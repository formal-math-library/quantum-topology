import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherFusion.Ribbon.Proofs.SingularPresheaf
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes

/-!
# Restriction along the constant families

A natural family on a prism is homotopic to the family of its restrictions to the parameters:
both are joined to the family at the larger of the two parameters.  Hence, as soon as an
injectively fibrant presheaf `Z` has invariant lifts, restriction along the constant families
`F ⟶ singularPresheaf p F` is a weak equivalence of maps into `Z`: the singular presheaf is freely
generated among such presheaves by `F`.

## Main results

* `HigherFusion.isWeakEquivalence_precomp_singularUnit`
* `HigherFusion.isWeakEquivalence_coherentNat_precomp_singularUnit`: the same for coherent
  transformations into a presheaf of Kan complexes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)

noncomputable section

namespace HigherFusion

/-- The first vertex where `t` is zero at the second, the larger of the two elsewhere. -/
def maxOperator {k n : SimplexCategory} (t : n ⟶ ⦋1⦌) (a b : k ⟶ n) : k ⟶ n :=
  SimplexCategory.Hom.mk
    ⟨fun i => if t.toOrderHom (b.toOrderHom i) = 0 then a.toOrderHom i
      else max (a.toOrderHom i) (b.toOrderHom i), fun i j h => by
      have ha := a.toOrderHom.monotone h
      have hb := b.toOrderHom.monotone h
      dsimp only
      split_ifs with hi hj hj
      · exact ha
      · exact ha.trans (le_max_left _ _)
      · exact absurd (le_antisymm (hj ▸ t.toOrderHom.monotone hb) (Fin.zero_le _)) hi
      · exact max_le_max ha hb⟩

/-- The operator is natural in the interval. -/
theorem maxOperator_comp {k n n' : SimplexCategory} (t : n' ⟶ ⦋1⦌) (u : n ⟶ n') (a b : k ⟶ n) :
    maxOperator (u ≫ t) a b ≫ u = maxOperator t (a ≫ u) (b ≫ u) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  change u.toOrderHom (if t.toOrderHom (u.toOrderHom (b.toOrderHom i)) = 0 then a.toOrderHom i
    else max (a.toOrderHom i) (b.toOrderHom i)) = if t.toOrderHom (u.toOrderHom (b.toOrderHom i)) =
      0
    then u.toOrderHom (a.toOrderHom i)
    else max (u.toOrderHom (a.toOrderHom i)) (u.toOrderHom (b.toOrderHom i))
  split_ifs
  · rfl
  · exact u.toOrderHom.monotone.map_max

/-- The operator is natural in the parameters. -/
theorem comp_maxOperator {k k' n : SimplexCategory} (g : k' ⟶ k) (t : n ⟶ ⦋1⦌) (a b : k ⟶ n) :
    maxOperator t (g ≫ a) (g ≫ b) = g ≫ maxOperator t a b :=
  rfl

/-- Where `t` is zero the operator is the first one. -/
theorem maxOperator_zero {k n : SimplexCategory} (a b : k ⟶ n) :
    maxOperator (SimplexCategory.const n ⦋1⦌ 0) a b = a :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
    change (if (0 : Fin 2) = 0 then a.toOrderHom i
      else max (a.toOrderHom i) (b.toOrderHom i)) = a.toOrderHom i
    exact if_pos rfl))

/-- Where `t` is one the operator is the larger one. -/
theorem maxOperator_one_comm {k n : SimplexCategory} (a b : k ⟶ n) :
    maxOperator (SimplexCategory.const n ⦋1⦌ 1) a b =
      maxOperator (SimplexCategory.const n ⦋1⦌ 1) b a := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  exact max_comm (a.toOrderHom i) (b.toOrderHom i)

variable {C : Type} [SmallCategory C] (p : C ⥤ SimplexCategory) (F : Cᵒᵖ ⥤ SSet.{0})
  (K : SSet.{0})

/-- The natural families at an operator formed from the two parameters of a family of
families. -/
def maxFamilies
    (h : ∀ {k n : SimplexCategory}, (n ⟶ ⦋1⦌) → (k ⟶ n) → (k ⟶ n) → (k ⟶ n))
    (hu : ∀ {k n n' : SimplexCategory} (t : n' ⟶ ⦋1⦌) (u : n ⟶ n') (a b : k ⟶ n),
      h (u ≫ t) a b ≫ u = h t (a ≫ u) (b ≫ u))
    (hg : ∀ {k k' n : SimplexCategory} (g : k' ⟶ k) (t : n ⟶ ⦋1⦌) (a b : k ⟶ n),
      h t (g ≫ a) (g ≫ b) = g ≫ h t a b) :
    (singularPresheaf p F ⋙ tensorRight K) ⋙ tensorRight Δ[1] ⟶
      singularPresheaf p (singularPresheaf p F ⋙ tensorRight K) where
  app J :=
    { app := fun n => ↾fun x =>
        { app := fun {L} f q =>
            ({ app := fun {M} g q' =>
                x.1.1.app (f ≫ g) (h (SSet.stdSimplex.objEquiv x.2) (p.map g.unop ≫ q) q')
               naturality := fun {M M'} g' g q' => by
                rw [← x.1.1.naturality, unop_comp, p.map_comp, Category.assoc (p.map g'.unop),
                  hg, Category.assoc f g g'] }, x.1.2)
          naturality := fun {L L'} g f q => by
            refine Prod.ext (SingularSimplex.ext' fun M g' q' => ?_) rfl
            change x.1.1.app ((f ≫ g) ≫ g') _ = x.1.1.app (f ≫ g ≫ g') _
            rw [Category.assoc, unop_comp, p.map_comp, Category.assoc] }
      naturality := fun n n' a => by
        refine TypeCat.homEquiv.injective (funext fun x => ?_)
        refine SingularSimplex.ext' fun L f q => Prod.ext ?_ rfl
        refine SingularSimplex.ext' fun M g q' => ?_
        change (F.obj M).map a (x.1.1.app (f ≫ g)
          (h (a.unop ≫ SSet.stdSimplex.objEquiv x.2) (p.map g.unop ≫ q) q' ≫ a.unop)) =
          (F.obj M).map a (x.1.1.app (f ≫ g)
            (h (SSet.stdSimplex.objEquiv x.2) (p.map g.unop ≫ q ≫ a.unop) (q' ≫ a.unop)))
        rw [hu, Category.assoc] }
  naturality J J' g := by
    refine SSet.hom_ext fun n => TypeCat.homEquiv.injective (funext fun x => ?_)
    refine SingularSimplex.ext' fun L f q => Prod.ext ?_ rfl
    refine SingularSimplex.ext' fun M g' q' => ?_
    change x.1.1.app (g ≫ f ≫ g') _ = x.1.1.app ((g ≫ f) ≫ g') _
    rw [Category.assoc]
    rfl

/-- The homotopy from restriction to the larger parameter. -/
def restrictionToMax :
    (singularPresheaf p F ⋙ tensorRight K) ⋙ tensorRight Δ[1] ⟶
      singularPresheaf p (singularPresheaf p F ⋙ tensorRight K) :=
  maxFamilies p F K (fun t a b => maxOperator t b a)
    (fun t u a b => maxOperator_comp t u b a) (fun g t a b => comp_maxOperator g t b a)

/-- The homotopy from evaluation to the larger parameter. -/
def evaluationToMax :
    (singularPresheaf p F ⋙ tensorRight K) ⋙ tensorRight Δ[1] ⟶
      singularPresheaf p (singularPresheaf p F ⋙ tensorRight K) :=
  maxFamilies p F K maxOperator maxOperator_comp comp_maxOperator

/-- The first homotopy starts at the families of restrictions. -/
theorem ι₀_restrictionToMax (J : Cᵒᵖ) :
    SSet.ι₀ ≫ (restrictionToMax p F K).app J =
      (singularUnit p (singularPresheaf p F ⋙ tensorRight K)).app J := by
  refine SSet.hom_ext fun n => TypeCat.homEquiv.injective (funext fun x => ?_)
  refine SingularSimplex.ext' fun L f q => Prod.ext ?_ rfl
  exact SingularSimplex.ext' fun M g q' =>
    congrArg (x.1.app (f ≫ g)) (maxOperator_zero q' (p.map g.unop ≫ q))

/-- The second homotopy starts at the families of values. -/
theorem ι₀_evaluationToMax (J : Cᵒᵖ) :
    SSet.ι₀ ≫ (evaluationToMax p F K).app J = (singularTensor p F K ≫
      singularMap p (Functor.whiskerRight (singularUnit p F) (tensorRight K))).app J := by
  refine SSet.hom_ext fun n => TypeCat.homEquiv.injective (funext fun x => ?_)
  refine SingularSimplex.ext' fun L f q => Prod.ext ?_ rfl
  exact SingularSimplex.ext' fun M g q' =>
    (congrArg (x.1.app (f ≫ g)) (maxOperator_zero (p.map g.unop ≫ q) q')).trans
      (x.1.naturality g f q)

/-- The two homotopies end at the same families. -/
theorem ι₁_restrictionToMax (J : Cᵒᵖ) :
    SSet.ι₁ ≫ (restrictionToMax p F K).app J = SSet.ι₁ ≫ (evaluationToMax p F K).app J := by
  refine SSet.hom_ext fun n => TypeCat.homEquiv.injective (funext fun x => ?_)
  refine SingularSimplex.ext' fun L f q => Prod.ext ?_ rfl
  refine SingularSimplex.ext' fun M g q' => ?_
  exact congrArg (x.1.app (f ≫ g)) (maxOperator_one_comm q' (p.map g.unop ≫ q))

variable {p F K} {Z : Cᵒᵖ ⥤ SSet.{0}}

/-- The families of restrictions and the families of values lie in one component of the maps into
`Z`. -/
theorem π₀_mk_singularUnit (w : singularPresheaf p (singularPresheaf p F ⋙ tensorRight K) ⟶ Z) :
    SSet.π₀.mk (mapSpace.ofHom (singularUnit p (singularPresheaf p F ⋙ tensorRight K) ≫ w)) =
      SSet.π₀.mk (mapSpace.ofHom ((singularTensor p F K ≫
        singularMap p (Functor.whiskerRight (singularUnit p F) (tensorRight K))) ≫ w)) := by
  let e₁ : singularPresheaf p F ⋙ tensorRight K ⟶
      (singularPresheaf p F ⋙ tensorRight K) ⋙ tensorRight Δ[1] :=
    { app := fun _ => SSet.ι₁
      naturality := fun _ _ _ => rfl }
  let m : singularPresheaf p F ⋙ tensorRight K ⟶ Z := e₁ ≫ evaluationToMax p F K ≫ w
  refine (mapSpace.π₀_mk_ofHom_of_homotopy (v := m) (restrictionToMax p F K ≫ w)
    (fun J => ?_) fun J => ?_).trans
    (mapSpace.π₀_mk_ofHom_of_homotopy (v := m) (evaluationToMax p F K ≫ w)
      (fun J => ?_) fun J => rfl).symm
  · rw [NatTrans.comp_app, ← Category.assoc, ι₀_restrictionToMax]
    rfl
  · change _ = SSet.ι₁ ≫ (evaluationToMax p F K ≫ w).app J
    rw [NatTrans.comp_app, ← Category.assoc, ι₁_restrictionToMax, Category.assoc]
    rfl
  · rw [NatTrans.comp_app, ← Category.assoc, ι₀_evaluationToMax]
    rfl

/-- The action on families keeps homotopies. -/
theorem π₀_mk_singularMap {X X' : Cᵒᵖ ⥤ SSet.{0}} (c : X' ⟶ singularPresheaf p X)
    (hZ : Canon.IsInjectivelyFibrant Z) {u v : X ⟶ Z}
    (h : SSet.π₀.mk (mapSpace.ofHom u) = SSet.π₀.mk (mapSpace.ofHom v))
    (r : singularPresheaf p Z ⟶ Z) :
    SSet.π₀.mk (mapSpace.ofHom ((c ≫ singularMap p u) ≫ r)) =
      SSet.π₀.mk (mapSpace.ofHom ((c ≫ singularMap p v) ≫ r)) := by
  obtain ⟨H, h₀, h₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hZ h
  refine mapSpace.π₀_mk_ofHom_of_homotopy
    (Functor.whiskerRight c (tensorRight Δ[1]) ≫ singularTensor p X Δ[1] ≫ singularMap p H ≫ r)
    (fun J => ?_) fun J => ?_ <;>
  · refine SSet.hom_ext fun n => TypeCat.homEquiv.injective (funext fun x => ?_)
    refine congrArg ((r.app J).app n) (SingularSimplex.ext' fun L f q => ?_)
    first
      | exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₀ L) n) _
      | exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ L) n) _

/-- **Restriction along the constant families is a weak equivalence of maps into an injectively
fibrant presheaf with invariant lifts.** -/
theorem isWeakEquivalence_precomp_singularUnit (hZ : Canon.IsInjectivelyFibrant Z)
    (hL : HasInvariantLifts p Z) (F : Cᵒᵖ ⥤ SSet.{0}) :
    Canon.IsWeakEquivalence (mapSpace.precomp (singularUnit p F) Z) := by
  have hu := mapSpace.isWeakEquivalence_precomp_of_levelwise
    (isLevelwiseWeakEquivalence_singularUnit p hZ hL) hZ
  obtain ⟨c, hc⟩ := hu.bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom (𝟙 Z)))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨r, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  refine mapSpace.isWeakEquivalence_precomp_of_bijective hZ _ fun K => ⟨?_, fun a => ?_⟩
  · have key : ∀ ψ : singularPresheaf p F ⋙ tensorRight K ⟶ Z,
        SSet.π₀.mk (mapSpace.ofHom ψ) = SSet.π₀.mk (mapSpace.ofHom
          ((singularTensor p F K ≫ singularMap p
            (Functor.whiskerRight (singularUnit p F) (tensorRight K) ≫ ψ)) ≫ r)) := fun ψ => by
      have h₁ := mapSpace.π₀_mk_ofHom_comp_left ψ hc
      rw [Category.comp_id, ← Category.assoc, ← singularUnit_singularMap, Category.assoc] at h₁
      rw [singularMap_comp]
      exact h₁.symm.trans ((π₀_mk_singularUnit _).trans (by simp only [Category.assoc]))
    intro a b hab
    obtain ⟨φ, rfl⟩ := a.mk_surjective
    obtain ⟨ψ, rfl⟩ := mapSpace.ofHom_surjective φ
    obtain ⟨φ', rfl⟩ := b.mk_surjective
    obtain ⟨ψ', rfl⟩ := mapSpace.ofHom_surjective φ'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at hab
    exact (key ψ).trans ((π₀_mk_singularMap _ hZ hab r).trans (key ψ').symm)
  · obtain ⟨φ, rfl⟩ := a.mk_surjective
    obtain ⟨u, rfl⟩ := mapSpace.ofHom_surjective φ
    refine ⟨SSet.π₀.mk (mapSpace.ofHom ((singularTensor p F K ≫ singularMap p u) ≫ r)), ?_⟩
    rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom, ← Category.assoc, ← Category.assoc,
      singularUnit_singularTensor, singularUnit_singularMap, Category.assoc]
    simpa only [Category.comp_id] using mapSpace.π₀_mk_ofHom_comp_left u hc

variable {G : Cᵒᵖ ⥤ SSet.{0}}

/-- The injective replacement keeps invariant lifts. -/
theorem HasInvariantLifts.injectiveReplacement (hL : HasInvariantLifts p G) :
    HasInvariantLifts p (Canon.InjectiveReplacement.obj G) := fun d m α => by
  obtain ⟨e, ι, ρ, hι, hG⟩ := hL d m α
  refine ⟨e, ι, ρ, hι, (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G (op d))).1 ?_⟩
  rw [← NatTrans.naturality]
  exact hG.comp (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G (op e))

/-- **Restriction along the constant families is a weak equivalence of coherent transformations
into a presheaf of Kan complexes with invariant lifts.** -/
theorem isWeakEquivalence_coherentNat_precomp_singularUnit
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (hL : HasInvariantLifts p G) (F : Cᵒᵖ ⥤ SSet.{0}) :
    HigherCat.IsWeakEquivalence (HigherCat.coherentNat.precomp (singularUnit p F) G) := by
  rw [HigherCat.Bridge.precomp_eq]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_precomp_singularUnit
        (Canon.InjectiveReplacement.isInjectivelyFibrant hG) hL.injectiveReplacement F)).comp
      (HigherCat.isWeakEquivalence_of_isIso _))

/-- The universal element of a represented presheaf. -/
def corepUniversalElement (c : Cᵒᵖ) : HigherCat.UniversalElement (coyoneda.obj (op c)) c where
  elt := 𝟙 c
  arrow f := f
  map_arrow f := Category.id_comp f
  arrow_map f := Category.id_comp f

end HigherFusion

end
