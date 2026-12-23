import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.HigherFusion.Condensation.Proofs.Locality.SuspensionMapping
import Canon.HigherFusion.Condensation.Proofs.Locality.SuspensionPushout
import Canon.HigherFusion.Condensation.Proofs.Locality.SuspensionTests

/-!
# Restriction along suspensions

Maps out of a suspension form a fibration over the pairs of objects, with the maps into the
morphisms between the two objects as fibres. So restriction along a suspended map is a weak
equivalence of coherent transformations as soon as restriction along the map is one into every
space of morphisms.

## Main results

* `HigherFusion.Condensation.isPullback_suspensionMap`
* `HigherFusion.Condensation.isWeakEquivalence_precomp_suspension_map`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom)

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The map out of the empty diagram is a monomorphism. -/
instance mono_fromEmpty (A : NUpleSimplicialSpace.{u} n) : Mono (fromEmpty A) := by
  have : ∀ K, Mono ((fromEmpty A).app K) := fun K => by
    have : ∀ j, Mono (((fromEmpty A).app K).app j) := fun j =>
      (mono_iff_injective _).2 fun x => PEmpty.elim x
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- Restriction is invariant under levelwise weak equivalences of targets with Kan levels. -/
theorem isWeakEquivalence_precomp_iff_of_levelwise {A B G G' : NUpleSimplicialSpace.{u} n}
    (f : A ⟶ B) (w : G ⟶ G') (kG : ∀ K, SSet.KanComplex (G.obj K))
    (kG' : ∀ K, SSet.KanComplex (G'.obj K)) (hw : ∀ K, IsWeakEquivalence (w.app K)) :
    IsWeakEquivalence (coherentNat.precomp f G) ↔
      IsWeakEquivalence (coherentNat.precomp f G') := by
  have hA := Bridge.isWeakEquivalence_postcomp A hw kG kG'
  have hB := Bridge.isWeakEquivalence_postcomp B hw kG kG'
  have e := coherentNat.precomp_postcomp f w
  exact ⟨fun h => IsWeakEquivalence.of_comp_left hB (e ▸ h.comp hA),
    fun h => IsWeakEquivalence.of_comp_right hA (e.symm ▸ hB.comp h)⟩

section Fibres

variable {A B : NUpleSimplicialSpace.{u} n} {R : NUpleSimplicialSpace.{u} (n + 1)} {a b : R.Obj}

/-- Maps out of the two objects are determined by their ends. -/
theorem HasEnds.ext_empty {K : SSet.{u}}
    {ψ ψ' : suspension.obj (emptyDiagram n) ⋙ tensorRight K ⟶ R}
    (h : HasEnds ψ a b) (h' : HasEnds ψ' a b) : ψ = ψ' :=
  NatTrans.ext <| funext fun Q => by
    ext j ⟨p, t⟩
    exact (h Q.unop j p t (eq_none_of_empty p)).trans (h' Q.unop j p t (eq_none_of_empty p)).symm

/-- A vertex of the maps out of the two objects has ends. -/
theorem exists_hasEnds (y : (Canon.mapSpace (suspension.obj (emptyDiagram n)) R) _⦋0⦌) :
    ∃ a b : R.Obj, HasEnds y a b := by
  obtain ⟨g, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  refine ⟨objMap g (suspensionPt _ 0), objMap g (suspensionPt _ 1), fun Q j p t hp => ?_⟩
  have h : p = ((suspension.obj (emptyDiagram n)).obj (op Q)).map
      (SimplexCategory.const j.unop ⦋0⦌ 0).op
      (((suspension.obj (emptyDiagram n)).map (toZero Q).op).app (op ⦋0⦌)
        (suspensionPt _ (p.1.1.down.toOrderHom 0))) := by
    obtain ⟨⟨⟨c⟩, z⟩, hz⟩ := p
    have hc : IsConstantMap c := hz.1 hp
    refine SuspensionSimplex.ext_of_isConstantMap ?_ hc
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    exact (le_antisymm (hc.symm ▸ c.toOrderHom.monotone (Fin.le_last i))
      (c.toOrderHom.monotone (Fin.zero_le i))).trans rfl
  change (g.app (op Q)).app j p = _
  rw [h, NatTrans.naturality_apply, ← NatTrans.comp_app_apply, g.naturality,
    NatTrans.comp_app_apply]
  unfold endValue
  refine congrArg _ (congrArg _ ?_)
  generalize p.1.1.down.toOrderHom 0 = v
  fin_cases v <;> rfl

/-- Constant simplices keep their ends. -/
theorem HasEnds.map {l l' : SimplexCategoryᵒᵖ}
    {ψ : (Canon.mapSpace (suspension.obj A) R).obj l} (h : HasEnds ψ a b) (θ : l ⟶ l') :
    HasEnds ((Canon.mapSpace (suspension.obj A) R).map θ ψ) a b :=
  fun Q j p _ hp => h Q j p _ hp

/-- **The fibres.** The maps out of a suspension over a pair of objects are the maps into the
strict morphisms between them. -/
theorem isPullback_suspensionMap (A : NUpleSimplicialSpace.{u} n) (a b : R.Obj)
    {y : (Canon.mapSpace (suspension.obj (emptyDiagram n)) R) _⦋0⦌} (hy : HasEnds y a b) :
    IsPullback (suspensionMap a b A) (SSet.stdSimplex.isTerminalObj₀.from _)
      (Canon.mapSpace.precomp (suspension.map (fromEmpty A)) R) (SSet.const y) := by
  have hp : ∀ {K : SSet.{u}} {ψ : suspension.obj A ⋙ tensorRight K ⟶ R}, HasEnds ψ a b →
      HasEnds (Functor.whiskerRight (suspension.map (fromEmpty A)) (tensorRight K) ≫ ψ) a b :=
    fun h Q j p t hp => h Q j (SuspensionSimplex.mapSpace (fromEmpty A) p) t
      (congrArg (Option.map _) hp)
  refine .of_forall_isPullback_app fun l => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext φ
    exact HasEnds.ext_empty (hp (hasEnds_suspensionTensor φ)) (hy.map _)
  · exact fun x x' h => suspensionMap_injective a b A l h.1
  · intro ψ s h
    have hψ : HasEnds ψ a b := by
      intro Q j p t hp
      let p' : SuspensionSimplex (emptyDiagram n) Q j :=
        ⟨(p.1.1, none), iff_of_true rfl (p.2.1 hp)⟩
      have e := hy.map (SimplexCategory.const l.unop ⦋0⦌ 0).op Q j p' t rfl
      have e' : ((Canon.mapSpace.precomp (suspension.map (fromEmpty A)) R).app l ψ) =
          (Canon.mapSpace (suspension.obj (emptyDiagram n)) R).map
            (SimplexCategory.const l.unop ⦋0⦌ 0).op y := h
      rw [← e'] at e
      refine Eq.trans (congrArg (fun q => (ψ.app (op Q)).app j (q, t)) ?_) e
      exact SuspensionSimplex.ext rfl hp
    obtain ⟨φ, hφ⟩ := (mem_range_suspensionMap_iff a b A ψ).2 hψ
    exact ⟨φ, hφ, point_obj_ext _ _⟩

/-- Restriction along a suspended map into an injectively fibrant space is a weak equivalence if
restriction along the map is one into all strict morphisms. -/
theorem isWeakEquivalence_mapSpace_precomp_suspension_map (f : A ⟶ B)
    (hR : Canon.IsInjectivelyFibrant R)
    (h : ∀ a b : R.Obj, IsWeakEquivalence (Canon.mapSpace.precomp f (Hom a b))) :
    IsWeakEquivalence (Canon.mapSpace.precomp (suspension.map f) R) := by
  have := mono_suspension_map (fromEmpty A)
  have := mono_suspension_map (fromEmpty B)
  have := Canon.mapSpace.fibration_precomp (suspension.map (fromEmpty A)) hR
  have := Canon.mapSpace.fibration_precomp (suspension.map (fromEmpty B)) hR
  have := Canon.mapSpace.kanComplex (X := suspension.obj A) hR
  have := Canon.mapSpace.kanComplex (X := suspension.obj B) hR
  have := Canon.mapSpace.kanComplex (X := suspension.obj (emptyDiagram n)) hR
  have e : fromEmpty A ≫ f = fromEmpty B := by
    ext K j x
    exact PEmpty.elim x
  refine isWeakEquivalence_of_isWeakEquivalence_fibres
    (p := Canon.mapSpace.precomp (suspension.map (fromEmpty B)) R)
    (q := Canon.mapSpace.precomp (suspension.map (fromEmpty A)) R) ?_ fun y => ?_
  · rw [← Canon.mapSpace.precomp_comp, ← Functor.map_comp, e]
  · obtain ⟨a, b, hy⟩ := exists_hasEnds y
    exact ⟨y, rfl, _, _, _, _, _, _, Canon.mapSpace.precomp f (Hom a b),
      isPullback_suspensionMap B a b hy, isPullback_suspensionMap A a b hy,
      (suspensionMap_precomp a b f).symm, h a b⟩

end Fibres

variable {A B : NUpleSimplicialSpace.{u} n} {G : NUpleSimplicialSpace.{u} (n + 1)}

/-- Restriction into a space of morphisms depends on the components of the ends only. -/
theorem isWeakEquivalence_precomp_homSpace_congr (f : A ⟶ B)
    (kG : ∀ K, SSet.KanComplex (G.obj K)) {x x' y y' : G.Obj}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y')
    (h : IsWeakEquivalence (coherentNat.precomp f (G.homSpace x y))) :
    IsWeakEquivalence (coherentNat.precomp f (G.homSpace x' y')) := by
  obtain ⟨P, -, -, e, -, -, kP, -, he, -, hpath⟩ := exists_pathMap (𝟙 G) kG kG
  obtain ⟨γ, rfl, rfl⟩ := hpath x x' hx
  obtain ⟨δ, rfl, rfl⟩ := hpath y y' hy
  have k : ∀ i, IsWeakEquivalence (coherentNat.precomp f (P.homSpace γ δ)) ↔
      IsWeakEquivalence (coherentNat.precomp f (G.homSpace (objMap (e i) γ) (objMap (e i) δ))) :=
    fun i => isWeakEquivalence_precomp_iff_of_levelwise f (homSpaceMap (e i) γ δ)
      (kanComplex_homSpace_obj kP γ δ) (kanComplex_homSpace_obj kG _ _)
      (isWeakEquivalence_homSpaceMap_app (e i) kP kG (he i) γ δ)
  exact (k 1).1 ((k 0).2 h)

/-- **Restriction along suspensions.** If restriction along `f` is a weak equivalence of coherent
transformations into every space of morphisms of `G`, so is restriction along the suspension of
`f` into `G`. -/
theorem isWeakEquivalence_precomp_suspension_map (f : A ⟶ B)
    (kG : ∀ K, SSet.KanComplex (G.obj K))
    (h : ∀ x y : G.Obj, IsWeakEquivalence (coherentNat.precomp f (G.homSpace x y))) :
    IsWeakEquivalence (coherentNat.precomp (suspension.map f) G) := by
  let R : NUpleSimplicialSpace.{u} (n + 1) := Canon.InjectiveReplacement.obj G
  let w : G ⟶ R := Canon.InjectiveReplacement.unit G
  have hw : ∀ K, IsWeakEquivalence (w.app K) := isWeakEquivalence_cobar_unit G
  have hR : Canon.IsInjectivelyFibrant R := Canon.InjectiveReplacement.isInjectivelyFibrant kG
  rw [isWeakEquivalence_precomp_iff_of_levelwise _ w kG hR.kanComplex_obj hw,
    isWeakEquivalence_coherentNat_precomp_iff _ hR]
  refine isWeakEquivalence_mapSpace_precomp_suspension_map f hR fun a b => ?_
  have hH := Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom a b hR
  rw [← isWeakEquivalence_coherentNat_precomp_iff _ hH,
    isWeakEquivalence_precomp_iff_of_levelwise f (homTo R a b) hH.kanComplex_obj
      (kanComplex_homSpace_obj hR.kanComplex_obj a b) (isWeakEquivalence_homTo hR a b)]
  have hs : ∀ a : R.Obj, ∃ x : G.Obj, SSet.π₀.mk (objMap w x) = SSet.π₀.mk a := fun a => by
    obtain ⟨c, hc⟩ := (hw (op (zeroIndex (n + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk a)
    obtain ⟨x, rfl⟩ := c.mk_surjective
    exact ⟨x, (SSet.mapπ₀_mk _ _).symm.trans hc⟩
  obtain ⟨x, hx⟩ := hs a
  obtain ⟨y, hy⟩ := hs b
  exact isWeakEquivalence_precomp_homSpace_congr f hR.kanComplex_obj hx hy
    ((isWeakEquivalence_precomp_iff_of_levelwise f (homSpaceMap w x y)
      (kanComplex_homSpace_obj kG x y) (kanComplex_homSpace_obj hR.kanComplex_obj _ _)
      (isWeakEquivalence_homSpaceMap_app w kG hR.kanComplex_obj hw x y)).1 (h x y))

end HigherFusion.Condensation
