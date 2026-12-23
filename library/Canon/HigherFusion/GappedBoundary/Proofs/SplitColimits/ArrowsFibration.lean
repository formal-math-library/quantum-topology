import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ArrowsInto
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CollapsedSquare
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections

/-!
# The arrows into an object form a right fibration

In a Segal space composition makes the arrows into an object a right fibration over their
sources. Along inner anodyne maps relative restriction is trivial since both exponentials are
Segal. Along the last vertex of the interval it is a base change of restriction from the square
with collapsed side to two of its sides. The last vertex of every simplex is composed from these.

## Main results

* `HigherFusion.SplitColimits.isRightFibration_arrowSource`
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Canon.SimplicialSpace Condensation

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ}

/-- A map of targets, along restrictions that are trivial fibrations into both, restricts
trivially. -/
theorem restrictsTrivially_of_precomp {J : Type} [SmallCategory J] {E B X X' : J ⥤ SSet.{u}}
    {p : E ⟶ B} (hp : IsInjectiveFibration p) (hB : IsInjectivelyFibrant B) (f : X ⟶ X')
    [Mono f] (hE : (MorphismProperty.monomorphisms SSet.{u}).rlp (mapSpace.precomp f E))
    (hB' : (MorphismProperty.monomorphisms SSet.{u}).rlp (mapSpace.precomp f B)) :
    RestrictsTrivially p f := by
  refine RestrictsTrivially.of_isWeakEquivalence hp hB
    ((IsWeakEquivalence.comp_iff_left (.of_rlp (MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (mapSpace.precomp f B) (mapSpace.postcomp X p)) hB'))).1 ?_)
  rw [relativeRestriction_snd]
  exact .of_rlp hE

/-- The cylinder of a row is the row of the product with the interval. -/
def rowCylinder (l : MultiSimplex (n + 1)) (K : SSet.{u}) :
    cylinder ((rowShape l).obj K) ⟶ (rowShape l).obj (Δ[1] ⊗ K) where
  app b :=
    { app := fun _ => ↾fun z => (z.2.1, (z.1.2, z.2.2))
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The comparison of the cylinder of a row is an isomorphism. -/
theorem isIso_rowCylinder (l : MultiSimplex (n + 1)) (K : SSet.{u}) :
    IsIso (rowCylinder l K) := by
  refine isIso_of_bijective _ fun b m => ⟨?_, ?_⟩
  · rintro ⟨⟨g, s⟩, h, x⟩ ⟨⟨g', s'⟩, h', x'⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 e₂
    exact Prod.ext (Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _)) e₃)
      (Prod.ext e₁ e₄)
  · rintro ⟨h, s, x⟩
    exact ⟨((⟨fun _ => SimplexCategory.const _ _ 0⟩, s), h, x), rfl⟩

/-- The cylinder of a row as a row. -/
def rowCylinderIso (l : MultiSimplex (n + 1)) (K : SSet.{u}) :
    cylinder ((rowShape l).obj K) ≅ (rowShape l).obj (Δ[1] ⊗ K) :=
  have := isIso_rowCylinder l K
  asIso (rowCylinder l K)

/-- The ends of the cylinder of a row. -/
theorem cylinderEnd_rowCylinder (l : MultiSimplex (n + 1)) (K : SSet.{u}) (v : Fin 2) :
    cylinderEnd ((rowShape l).obj K) v ≫ (rowCylinderIso l K).hom =
      (rowShape l).map (prismEnd K v) := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext x
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun _ => rfl)))

/-- The comparison of cylinders of rows is natural. -/
theorem rowCylinder_naturality (l : MultiSimplex (n + 1)) {K L : SSet.{u}} (c : K ⟶ L) :
    cylinderMap ((rowShape l).map c) ≫ (rowCylinderIso l L).hom =
      (rowCylinderIso l K).hom ≫ (rowShape l).map (Δ[1] ◁ c) := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext x
  rfl

section Collapse

variable {G : MultiSimplicialSpace.{u} (n + 1)} (q : (G.obj (op fun _ => ⦋0⦌)) _⦋0⦌)
  {X X' Y C C' T : MultiSimplicialSpace.{u} (n + 1)} {f : X ⟶ X'} {g : X ⟶ Y} {g' : X' ⟶ Y}
  {iC : cylinder X ⟶ C} {jC : Y ⟶ C} {iC' : cylinder X' ⟶ C'} {jC' : Y ⟶ C'}
  {rT : X' ⟶ T} {cT : C ⟶ T}

/-- Relative restriction of arrows into `q` along `f` is trivial when restriction from the
collapsed cylinder of its target to the collapsed cylinder of its source glued with the target
is a trivial fibration. -/
theorem restrictsTrivially_of_collapse
    (sC : IsPushout (cylinderEnd X 1) g iC jC) (sC' : IsPushout (cylinderEnd X' 1) g' iC' jC')
    (sT : IsPushout f (cylinderEnd X 0 ≫ iC) rT cT) {d : T ⟶ C'}
    (hd₁ : rT ≫ d = cylinderEnd X' 0 ≫ iC') (hd₂ : iC ≫ cT ≫ d = cylinderMap f ≫ iC')
    (hd₃ : jC ≫ cT ≫ d = jC')
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (mapSpace.precomp d G)) :
    RestrictsTrivially (arrowSource G q) f := by
  let pY : mapSpace X (arrowsInto G q) ⟶ mapSpace Y G :=
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ mapPoint (constMap G q Y)
  let pY' : mapSpace X' (arrowsInto G q) ⟶ mapSpace Y G :=
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ mapPoint (constMap G q Y)
  let τ := (mapSpace.isPullback_precomp sC G).lift (track G q X) pY (by
    simp only [pY, Category.assoc, mapPoint_precomp, comp_constMap, track_cylinderEnd_one])
  let φ := (mapSpace.isPullback_precomp sC' G).lift (track G q X') pY' (by
    simp only [pY', Category.assoc, mapPoint_precomp, comp_constMap, track_cylinderEnd_one])
  have hτ : τ ≫ mapSpace.precomp iC G = track G q X := IsPullback.lift_fst _ _ _ _
  have hτ' : τ ≫ mapSpace.precomp jC G = pY := IsPullback.lift_snd _ _ _ _
  have hφ : φ ≫ mapSpace.precomp iC' G = track G q X' := IsPullback.lift_fst _ _ _ _
  have hφ' : φ ≫ mapSpace.precomp jC' G = pY' := IsPullback.lift_snd _ _ _ _
  let ψ := (mapSpace.isPullback_precomp sT G).lift
    (pullback.fst (mapSpace.precomp f G) (mapSpace.postcomp X (arrowSource G q)))
    (pullback.snd _ _ ≫ τ) (by
      rw [Category.assoc, mapSpace.precomp_comp, reassoc_of% hτ, track_cylinderEnd_zero,
        pullback.condition])
  have hψ : ψ ≫ mapSpace.precomp rT G = pullback.fst _ _ := IsPullback.lift_fst _ _ _ _
  have hψ' : ψ ≫ mapSpace.precomp cT G = pullback.snd _ _ ≫ τ := IsPullback.lift_snd _ _ _ _
  have sq : IsPullback φ (relativeRestriction (arrowSource G q) f) (mapSpace.precomp d G) ψ := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.isLimitAux' _ fun s => ?_⟩⟩
    · refine (mapSpace.isPullback_precomp sT G).hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hψ, relativeRestriction_fst, ← mapSpace.precomp_comp,
          hd₁, mapSpace.precomp_comp, reassoc_of% hφ, track_cylinderEnd_zero]
      · rw [Category.assoc, Category.assoc, hψ', relativeRestriction_snd_assoc,
          ← mapSpace.precomp_comp]
        refine (mapSpace.isPullback_precomp sC G).hom_ext ?_ ?_
        · rw [Category.assoc, Category.assoc, hτ, ← mapSpace.precomp_comp, hd₂,
            mapSpace.precomp_comp, reassoc_of% hφ, precomp_track]
        · rw [Category.assoc, Category.assoc, hτ', ← mapSpace.precomp_comp, hd₃, hφ']
          simp only [pY, pY', ← Category.assoc]
          exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · have w : s.fst ≫ mapSpace.precomp d G = s.snd ≫ ψ := s.condition
      have hj : s.fst ≫ mapSpace.precomp jC' G =
          SSet.stdSimplex.isTerminalObj₀.from _ ≫ mapPoint (constMap G q Y) := by
        rw [← hd₃, mapSpace.precomp_comp, mapSpace.precomp_comp, Category.assoc, reassoc_of% w,
          reassoc_of% hψ', hτ']
        simp only [pY, ← Category.assoc]
        exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      let m := (isPullback_track G q X').lift (s.fst ≫ mapSpace.precomp iC' G)
        (SSet.stdSimplex.isTerminalObj₀.from _) (by
          rw [Category.assoc, ← mapSpace.precomp_comp, sC'.w, mapSpace.precomp_comp,
            reassoc_of% hj, mapPoint_precomp, comp_constMap])
      have hm : m ≫ track G q X' = s.fst ≫ mapSpace.precomp iC' G := IsPullback.lift_fst _ _ _ _
      refine ⟨m, ?_, ?_, fun {m'} h₁ _ => ?_⟩
      · change m ≫ φ = s.fst
        refine (mapSpace.isPullback_precomp sC' G).hom_ext ?_ ?_
        · rw [Category.assoc, hφ, hm]
        · rw [Category.assoc, hφ', hj]
          simp only [pY', ← Category.assoc]
          exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · change m ≫ relativeRestriction (arrowSource G q) f = s.snd
        refine pullback.hom_ext ?_ ((isPullback_track G q X).hom_ext ?_
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
        · rw [Category.assoc, relativeRestriction_fst]
          refine (congrArg (m ≫ ·) (track_cylinderEnd_zero G q X').symm).trans ?_
          rw [reassoc_of% hm, ← mapSpace.precomp_comp, ← hd₁, mapSpace.precomp_comp, reassoc_of% w,
            hψ]
        · rw [Category.assoc, Category.assoc, relativeRestriction_snd_assoc, precomp_track,
            reassoc_of% hm, ← mapSpace.precomp_comp, ← hd₂, mapSpace.precomp_comp,
            mapSpace.precomp_comp, Category.assoc, reassoc_of% w, reassoc_of% hψ', hτ,
            ← Category.assoc]
      · obtain ⟨m₁, rfl⟩ : ∃ m₁ : s.pt ⟶ mapSpace X' (arrowsInto G q), m₁ = m' := ⟨m', rfl⟩
        replace h₁ : m₁ ≫ φ = s.fst := h₁
        refine (isPullback_track G q X').hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        rw [hm, ← h₁, Category.assoc, hφ]
  exact MorphismProperty.of_isPullback sq h

end Collapse

variable {G : MultiSimplicialSpace.{u} (n + 1)} (q : (G.obj (op fun _ => ⦋0⦌)) _⦋0⦌)
  (hG : IsInjectivelyFibrant G) (hS : G.IsNUpleSegalSpace)

include hG hS

/-- Relative restriction of the arrows along an inner anodyne map read in the first index is
trivial. -/
theorem restrictsTrivially_inner {K L : SSet.{u}} {c : K ⟶ L} [Mono c]
    (hc : SSet.innerAnodyneExtensions c) (l : MultiSimplex (n + 1)) :
    RestrictsTrivially (arrowSource G q) ((rowShape l).map c) := by
  have := mono_rowShape_map l c
  have := mono_rowShape_map.{u} (fun _ : Fin (n + 1) => ⦋0⦌)
    (∂Δ[1] : SSet.Subcomplex Δ[1]).ι
  have h : ∀ W : MultiSimplicialSpace.{u} (n + 1), (MorphismProperty.monomorphisms SSet.{u}).rlp
      (mapSpace.precomp ((rowShape l).map c) (diagramExp W G)) := fun W =>
    (rlp_precomp_alongDirection (discreteSpaceMap c) _ _).2
      (restrictionEquivalences_of_innerAnodyne
        (isDiscretelyFibrant_direction (isInjectivelyFibrant_diagramExp W hG) 0 l)
        (isSegalSpace_direction_diagramExp hS hG W 0 l) hc)
  exact (restrictsTrivially_of_precomp (isInjectiveFibration_pre rowEndsIncl hG)
    (isInjectivelyFibrant_diagramExp _ hG) _ (h _) (h _)).base_change
      (IsPullback.of_hasPullback _ _)

/-- Relative restriction of the arrows to the final vertex of an edge is trivial. -/
theorem restrictsTrivially_edge (l : MultiSimplex (n + 1)) :
    RestrictsTrivially (arrowSource G q) ((rowShape l).map (Condensation.lastVertex ⦋1⦌)) := by
  have := (rowShapeAdjunction.{u} l).leftAdjoint_preservesColimits.{0, 0}
  let F := rowShape.{u} l
  let X := F.obj (Δ[0] : SSet.{u})
  let X' := F.obj (Δ[1] : SSet.{u})
  let e := rowCylinderIso l (Δ[0] : SSet.{u})
  let e' := rowCylinderIso l (Δ[1] : SSet.{u})
  have sC : IsPushout (cylinderEnd X 1) (𝟙 X) (𝟙 _) (cylinderEnd X 1) :=
    IsPushout.of_vert_isIso ⟨by simp⟩
  have sC' : IsPushout (cylinderEnd X' 1)
      (F.map (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})))
      (e'.hom ≫ F.map (pushout.inl (prismEnd (Δ[1] : SSet.{u}) 1)
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))))
      (F.map (pushout.inr (prismEnd (Δ[1] : SSet.{u}) 1)
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})))) := by
    refine ((IsPushout.of_hasPushout (prismEnd (Δ[1] : SSet.{u}) 1)
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))).map F).of_iso (Iso.refl _)
      e'.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Iso.comp_inv_eq]
      exact (cylinderEnd_rowCylinder l _ 1).symm
    · simp
    · simp
    · simp
  have sT : IsPushout (F.map (Condensation.lastVertex.{u} ⦋1⦌)) (cylinderEnd X 0 ≫ 𝟙 _)
      (F.map (pushout.inr (prismEnd (Δ[0] : SSet.{u}) 0)
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))))
      (e.hom ≫ F.map (pushout.inl (prismEnd (Δ[0] : SSet.{u}) 0)
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))) := by
    refine ((IsPushout.of_hasPushout (prismEnd (Δ[0] : SSet.{u}) 0)
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).flip.map F).of_iso (Iso.refl _)
      (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, Iso.symm_hom,
        Iso.comp_inv_eq]
      exact (cylinderEnd_rowCylinder l _ 0).symm
    · simp
    · simp
  refine restrictsTrivially_of_collapse q sC sC' sT (d := F.map sidesToSquare) ?_ ?_ ?_ ?_
  · rw [← F.map_comp, sidesToSquare, pushout.inr_desc, F.map_comp, ← cylinderEnd_rowCylinder,
      Category.assoc]
  · rw [Category.id_comp, Category.assoc, ← F.map_comp, sidesToSquare, pushout.inl_desc,
      F.map_comp, reassoc_of% rowCylinder_naturality l (Condensation.lastVertex.{u} ⦋1⦌)]
    rfl
  · have hc : cylinderEnd X 1 ≫ e.hom = F.map (prismEnd (Δ[0] : SSet.{u}) 1) :=
      cylinderEnd_rowCylinder l _ 1
    simp only [Category.assoc]
    rw [reassoc_of% hc, ← F.map_comp, ← F.map_comp, sidesToSquare, pushout.inl_desc]
    refine congrArg F.map ?_
    have w : prismEnd (Δ[0] : SSet.{u}) 1 ≫
        Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) =
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ prismEnd Δ[1] 1 := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [prismEnd, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc,
          Category.id_comp, Category.comp_id]
      rw [← Category.assoc]
      exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [reassoc_of% w, pushout.condition, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ SSet.stdSimplex.isTerminalObj₀.from _)
        (𝟙 (Δ[0] : SSet.{u})), Category.id_comp]
  · exact (rlp_precomp_alongDirection (discreteSpaceMap sidesToSquare) _ _).2
      (restrictionEquivalences_sidesToSquare (isDiscretelyFibrant_direction hG 0 l)
        (hS.isSegal 0 l))

/-- Relative restriction of the arrows to the last vertex of every simplex is trivial. -/
theorem restrictsTrivially_lastVertex : ∀ (a : ℕ) (l : MultiSimplex (n + 1)),
    RestrictsTrivially (arrowSource G q) ((rowShape l).map (Condensation.lastVertex.{u} ⦋a⦌))
  | 0, l => by
    have h : Condensation.lastVertex.{u} ⦋0⦌ = 𝟙 _ :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h]
    exact restrictsTrivially_inner q hG hS (SSet.innerAnodyneExtensions.of_isIso _) l
  | a + 1, l => by
    have := (rowShapeAdjunction.{u} l).leftAdjoint_preservesColimits.{0, 0}
    let edge : (⦋1⦌ : SimplexCategory) ⟶ ⦋1 + a⦌ := frontIncl 1 a
    let back : (⦋a⦌ : SimplexCategory) ⟶ ⦋1 + a⦌ := backIncl 1 a
    have : Mono edge := SimplexCategory.mono_iff_injective.2 fun i j h =>
      Fin.ext (congrArg Fin.val h :)
    have : Mono back := SimplexCategory.mono_iff_injective.2 fun i j h =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : 1 + (i : ℕ) = 1 + (j : ℕ)))
    let v : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.const _ _ (Fin.last 1)
    have : Mono v := SimplexCategory.mono_iff_injective.2 fun x y _ =>
      Subsingleton.elim (α := Fin 1) x y
    have := mono_stdSimplexMap.{u} edge
    have := mono_stdSimplexMap.{u} back
    have := mono_stdSimplexMap.{u} v
    have := mono_stdSimplexMap.{u} (v ≫ edge)
    let A := SSet.Subcomplex.range (SSet.stdSimplex.{u}.map edge)
    let B := SSet.Subcomplex.range (SSet.stdSimplex.{u}.map back)
    let P := SSet.Subcomplex.range (SSet.stdSimplex.{u}.map (v ≫ edge))
    have bic : SSet.Subcomplex.BicartSq P A B (A ⊔ B) := by
      refine ⟨rfl, ?_⟩
      ext d x
      constructor
      · rintro ⟨⟨y, rfl⟩, z, hz⟩
        refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
          SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun i => Fin.ext ?_)))⟩
        have e : 1 + ((SSet.stdSimplex.objEquiv z).toOrderHom i : ℕ) =
            ((SSet.stdSimplex.objEquiv y).toOrderHom i : ℕ) := congrArg
          (fun f => ((SSet.stdSimplex.objEquiv f).toOrderHom i : ℕ)) hz
        have : ((SSet.stdSimplex.objEquiv y).toOrderHom i : ℕ) < 2 :=
          ((SSet.stdSimplex.objEquiv y).toOrderHom i).isLt
        change 1 = ((SSet.stdSimplex.objEquiv y).toOrderHom i : ℕ)
        omega
      · rintro ⟨t, rfl⟩
        refine ⟨⟨(SSet.stdSimplex.map v).app _ t, ?_⟩,
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), ?_⟩
        · exact SSet.stdSimplex.objEquiv.injective rfl
        · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun i => Fin.ext rfl)))
    let eA : Arrow.mk (Condensation.lastVertex.{u} ⦋1⦌) ≅
        Arrow.mk (SSet.Subcomplex.homOfLE bic.le₁₂) := by
      have : Mono (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map (v ≫ edge))) :=
        mono_of_mono_fac (SSet.Subcomplex.toRange_ι _)
      have : Mono (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map edge)) :=
        mono_of_mono_fac (SSet.Subcomplex.toRange_ι _)
      have := isIso_of_mono_of_epi (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map (v ≫ edge)))
      have := isIso_of_mono_of_epi (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map edge))
      refine Arrow.isoMk (asIso (SSet.Subcomplex.toRange (SSet.stdSimplex.map (v ≫ edge))))
        (asIso (SSet.Subcomplex.toRange (SSet.stdSimplex.map edge))) ?_
      rw [← cancel_mono A.ι]
      exact (SSet.stdSimplex.{u}.map_comp v edge)
    have hedge : RestrictsTrivially (arrowSource G q)
        ((rowShape l).map (SSet.Subcomplex.homOfLE bic.le₁₂)) :=
      (restrictsTrivially_iff _ _).2 fun _ _ i hi =>
        (HasLiftingProperty.iff_of_arrow_iso_left ((rowShape l).mapArrow.mapIso eA) _).1
          ((restrictsTrivially_iff _ _).1 (restrictsTrivially_edge q hG hS l) i hi)
    have hsum : RestrictsTrivially (arrowSource G q)
        ((rowShape l).map (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map back) ≫
          SSet.Subcomplex.homOfLE bic.le₃₄)) := by
      have : Mono (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map back)) :=
        mono_of_mono_fac (SSet.Subcomplex.toRange_ι _)
      have := isIso_of_mono_of_epi (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map back))
      rw [Functor.map_comp]
      exact (restrictsTrivially_inner q hG hS (SSet.innerAnodyneExtensions.of_isIso _) l).comp
        (RestrictsTrivially.of_isPushout (bic.isPushout.flip.map (rowShape l)) hedge)
    have h : Condensation.lastVertex.{u} ⦋a⦌ ≫
        (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map back) ≫
          SSet.Subcomplex.homOfLE bic.le₃₄) ≫ (A ⊔ B).ι =
        SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1 + a⦌ (Fin.last (1 + a))) := by
      rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]
      exact (SSet.stdSimplex.map_comp _ _).symm
    have key := ((restrictsTrivially_lastVertex a l).comp hsum).comp
      (restrictsTrivially_inner q hG hS (innerAnodyne_spine 1 a) l)
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc] at key
    have e : (rowShape l).map (Condensation.lastVertex.{u} ⦋1 + a⦌) =
        (rowShape l).map (Condensation.lastVertex.{u} ⦋a⦌ ≫
          (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map back) ≫
            SSet.Subcomplex.homOfLE bic.le₃₄) ≫ (A ⊔ B).ι) := congrArg _ h.symm
    rw [Nat.add_comm a 1, e]
    exact key

/-- **The arrows into an object of a Segal space form a right fibration.** -/
theorem isRightFibration_arrowSource : IsRightFibration (arrowSource G q) :=
  ⟨isInjectiveFibration_arrowSource G q hG, fun l a => by
    induction a using SimplexCategory.rec with | _ a
    exact restrictsTrivially_lastVertex q hG hS a l⟩

end HigherFusion.SplitColimits
