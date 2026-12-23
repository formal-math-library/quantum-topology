import Canon.HigherFusion.Condensation.Proofs.Fibration.LastVertexClass
import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeExponential
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MultiPower

/-!
# Right fibrations of multi-simplicial spaces

A map of `(n + 1)`-uple simplicial spaces is a right fibration when it is an injective fibration
and, at all values of the later indices, relative restriction to the last vertices of the first
index is trivial: the square of last-vertex maps is a homotopy pullback. Relative restriction is
then trivial along every right anodyne map in the first index, and stays so after multiplying by
any multi-simplicial space.

## Main definitions

* `HigherFusion.Condensation.rowShape l`: a simplicial set in the first index at later indices.
* `HigherFusion.Condensation.IsRightFibration p`: the right fibrations.

## Main results

* `HigherFusion.Condensation.IsRightFibration.restrictsTrivially_rowShape`
* `HigherFusion.Condensation.IsRightFibration.restrictsTrivially_product`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

variable {n : ℕ}

/-- A simplicial set read in the first index, at the values `l` of the later ones. -/
def rowShape (l : MultiSimplex (n + 1)) : SSet.{u} ⥤ MultiSimplicialSpace.{u} (n + 1) :=
  (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ) ⋙ alongDirection 0 l

/-- Reading a simplicial set in the first index has a right adjoint. -/
noncomputable def rowShapeAdjunction (l : MultiSimplex (n + 1)) :
    rowShape.{u} l ⊣ (Functor.whiskeringLeft _ _ SSet.{u}).obj (directionFunctor 0 l).op ⋙
      (Functor.whiskeringRight _ _ _).obj lim :=
  discreteSpaceAdjunction.comp (alongDirectionAdjunction 0 l)

/-- Reading in the first index preserves monomorphisms. -/
theorem mono_rowShape_map (l : MultiSimplex (n + 1)) {K L : SSet.{u}} (c : K ⟶ L) [Mono c] :
    Mono ((rowShape l).map c) :=
  have : Mono (discreteSpaceMap c) := mono_discreteSpaceMap c
  mono_alongDirection_map (discreteSpaceMap c)

/-- A right fibration of multi-simplicial spaces: an injective fibration along which relative
restriction to the last vertices in the first index is trivial. -/
structure IsRightFibration {E B : MultiSimplicialSpace.{u} (n + 1)} (p : E ⟶ B) : Prop where
  isInjectiveFibration : IsInjectiveFibration p
  lastVertex (l : MultiSimplex (n + 1)) (a : SimplexCategory) :
    RestrictsTrivially p ((rowShape l).map (Condensation.lastVertex a))

/-- The maps of simplicial sets along which, read in the first index at any later values,
relative restriction over `p` is trivial; they are monomorphisms. -/
def rowTrivial {E B : MultiSimplicialSpace.{u} (n + 1)} (p : E ⟶ B) :
    MorphismProperty SSet.{u} :=
  fun _ _ c => ∀ l, RestrictsTrivially p ((rowShape l).map c)

/-- The last vertex of a simplex is a monomorphism. -/
instance mono_lastVertex (a : SimplexCategory) : Mono (lastVertex.{u} a) :=
  have : Mono (SimplexCategory.const ⦋0⦌ a (Fin.last a.len)) :=
    SimplexCategory.mono_iff_injective.2 fun x y _ => Subsingleton.elim (α := Fin 1) x y
  mono_stdSimplexMap _

namespace IsRightFibration

variable {E B : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B} (hp : IsRightFibration p)
  (hB : IsInjectivelyFibrant B)

include hp hB

/-- The maps of simplicial sets with trivial relative restriction form a last-vertex class. -/
theorem isLastVertexClass_rowTrivial : IsLastVertexClass (rowTrivial p) where
  respectsIso := MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun c c' e hc l =>
    (restrictsTrivially_iff p _).2 fun _ _ i hi =>
      have := (restrictsTrivially_iff p _).1 (hc l) i hi
      HasLiftingProperty.of_arrow_iso_left ((rowShape l).mapArrow.mapIso e) _
  last_mem a l := hp.lastVertex l a
  comp_mem f g hf hg l := by
    rw [Functor.map_comp]
    exact (hf l).comp (hg l)
  of_isPushout sq hb l := by
    have := (rowShapeAdjunction.{u} l).leftAdjoint_preservesColimits.{0, 0}
    exact RestrictsTrivially.of_isPushout (sq.map (rowShape l)) (hb l)
  of_comp f g _ hf hfg l :=
    have := mono_rowShape_map l g
    RestrictsTrivially.of_comp hp.isInjectiveFibration hB (hf l)
      (by rw [← Functor.map_comp]; exact hfg l)

/-- Relative restriction along a right anodyne map in the first index is trivial. -/
theorem restrictsTrivially_rowShape {K L : SSet.{u}} {c : K ⟶ L} (hc : SSet.rightAnodyne c)
    (l : MultiSimplex (n + 1)) : RestrictsTrivially p ((rowShape l).map c) := by
  refine (hp.isLastVertexClass_rowTrivial hB).of_rightAnodyne (fun c I hI hcI l => ?_) hc l
  refine (restrictsTrivially_iff p _).2 fun _ _ i hi =>
    ((rowShapeAdjunction l).hasLiftingProperty_iff c _).2 (hcI _ fun _ _ g hg => ?_)
  exact ((rowShapeAdjunction l).hasLiftingProperty_iff g _).1
    ((restrictsTrivially_iff p _).1 (hI g hg l) i hi)

end IsRightFibration

/-- The product of a simplex with a last vertex is right anodyne. -/
theorem rightAnodyne_whiskerLeft_lastVertex (P : SSet.{u}) (b : SimplexCategory) :
    SSet.rightAnodyne (P ◁ lastVertex.{u} b) := by
  induction b using SimplexCategory.rec with | _ b
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[b] := lastVertex ⦋b⦌
  let C : (P ⊗ Δ[b]).Subcomplex := SSet.Subcomplex.range (P ◁ v)
  let h : (Δ[b] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[b] :=
    { app := fun d => ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i => if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0
          then (SSet.stdSimplex.objEquiv x.1).toOrderHom i else Fin.last b, fun i j hij => by
          dsimp only
          split_ifs with h₁ h₂ h₂
          · exact (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hij
          · exact Fin.le_last _
          · exact absurd (le_antisymm
              (((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hij).trans_eq h₂)
              (Fin.zero_le _)) h₁
          · exact le_rfl⟩)
      naturality := fun _ _ _ => rfl }
  have hh : ∀ (d : SimplexCategoryᵒᵖ) (x : (Δ[b] : SSet.{u}).obj d × (Δ[1] : SSet.{u}).obj d)
      (i : Fin (d.unop.len + 1)), (SSet.stdSimplex.objEquiv (h.app d x)).toOrderHom i =
      if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0
        then (SSet.stdSimplex.objEquiv x.1).toOrderHom i else Fin.last b := fun d x i => by
    rfl
  let H : (P ⊗ Δ[b]) ⊗ Δ[1] ⟶ P ⊗ Δ[b] := (α_ _ _ _).hom ≫ P ◁ h
  have hC : ∀ (d : SimplexCategoryᵒᵖ) (z : (P ⊗ Δ[b]).obj d), z ∈ C.obj d ↔
      ∀ i, (SSet.stdSimplex.objEquiv z.2).toOrderHom i = Fin.last b := fun d z => by
    constructor
    · rintro ⟨y, rfl⟩ i
      rfl
    · intro hz
      refine ⟨(z.1, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)),
        Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_)⟩
      ext i : 3
      exact (hz i).symm
  have hana : SSet.rightAnodyne C.ι := by
    refine SSet.rightAnodyne_of_deformation C H (SSet.hom_ext fun d => ?_) fun d x hx => ?_
    · ext z
      refine Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_)
      ext i : 3
      exact (hh d (z.2, _) i).trans (if_pos rfl)
    · change H.app d x ∈ C.obj d
      refine (hC d _).2 fun i => (hh d (x.1.2, x.2) i).trans ?_
      rcases hx with ⟨-, hx₂⟩ | ⟨hx₁, -⟩
      rotate_left
      · split_ifs
        · exact (hC d x.1).1 hx₁ i
        · rfl
      · have hx' : x.2 ∈ (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex).obj d := hx₂
        rw [SSet.horn_eq_iSup] at hx'
        simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx'
        obtain ⟨⟨j, hj⟩, hx'⟩ := hx'
        have hji := (SSet.stdSimplex.mem_face_iff _ x.2).1 hx' i
        refine if_neg fun h₀ => ?_
        rw [Finset.mem_compl, Finset.mem_singleton] at hji
        exact hji (h₀.trans (Fin.ext (by
          have := j.isLt; have : (j : ℕ) ≠ 1 := fun h => hj (Fin.ext h); simp; omega)))
  have : Mono (P ◁ v) :=
    ⟨fun f g w => CartesianMonoidalCategory.hom_ext _ _ (by simpa using w =≫ fst _ _)
      ((cancel_mono v).1 (by simpa using w =≫ snd _ _))⟩
  have : Mono (SSet.Subcomplex.toRange (P ◁ v)) :=
    mono_of_mono_fac (SSet.Subcomplex.toRange_ι (P ◁ v))
  have : IsIso (SSet.Subcomplex.toRange (P ◁ v)) := isIso_of_mono_of_epi _
  let e : Arrow.mk (P ◁ v) ≅ Arrow.mk C.ι :=
    Arrow.isoMk (asIso (SSet.Subcomplex.toRange (P ◁ v))) (Iso.refl _)
      ((SSet.Subcomplex.toRange_ι _).trans (Category.comp_id _).symm)
  exact (SSet.rightAnodyne.arrow_mk_iso_iff e).2 hana

namespace IsRightFibration

variable {E B : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B} (hp : IsRightFibration p)
  (hB : IsInjectivelyFibrant B)

include hp hB

/-- Relative restriction along the product of a simplicial set with a right anodyne map in the
first index is trivial. -/
theorem rowTrivial_whiskerLeft (P : SSet.{u}) {K L : SSet.{u}} {c : K ⟶ L}
    (hc : SSet.rightAnodyne c) : rowTrivial p (P ◁ c) := by
  have hW := hp.isLastVertexClass_rowTrivial hB
  have hm : ∀ {K L : SSet.{u}} (c : K ⟶ L) [Mono c], Mono (P ◁ c) := fun c _ =>
    ⟨fun f g w => CartesianMonoidalCategory.hom_ext _ _ (by simpa using w =≫ fst _ _)
      ((cancel_mono c).1 (by simpa using w =≫ snd _ _))⟩
  have hP : IsLastVertexClass fun _ _ c => rowTrivial p (P ◁ c) :=
    { respectsIso := MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun c c' e hc =>
        have := hW.respectsIso
        ((rowTrivial p).arrow_mk_iso_iff ((tensorLeft P).mapArrow.mapIso e)).1 hc
      last_mem := fun a => hp.restrictsTrivially_rowShape hB
        (rightAnodyne_whiskerLeft_lastVertex P a)
      comp_mem := fun f g hf hg => by
        rw [MonoidalCategory.whiskerLeft_comp]
        exact hW.comp_mem _ _ hf hg
      of_isPushout := fun sq hb => by
        have := (ihom.adjunction P).leftAdjoint_preservesColimits.{0, 0}
        exact hW.of_isPushout (sq.map (tensorLeft P)) hb
      of_comp := fun f g _ hf hfg =>
        have := hm g
        hW.of_comp (P ◁ f) _ hf (by rw [← MonoidalCategory.whiskerLeft_comp]; exact hfg) }
  refine hP.of_rightAnodyne (fun c I hI hcI l => ?_) hc
  let adj := (ihom.adjunction P).comp (rowShapeAdjunction l)
  refine (restrictsTrivially_iff p _).2 fun _ _ i hi =>
    (adj.hasLiftingProperty_iff c _).2 (hcI _ fun _ _ g hg => ?_)
  exact (adj.hasLiftingProperty_iff g _).1
    ((restrictsTrivially_iff p _).1 (hI g hg l) i hi)

/-- Relative restriction along the product of a diagram with a right anodyne map in the first
index is trivial. -/
theorem restrictsTrivially_product {K L : SSet.{u}} {c : K ⟶ L} [Mono c]
    (hc : SSet.rightAnodyne c) (X : MultiSimplicialSpace.{u} (n + 1)) :
    RestrictsTrivially p ((rowShape (fun _ => ⦋0⦌)).map c ▷ X) := by
  have := mono_rowShape_map (fun _ : Fin (n + 1) => ⦋0⦌) c
  refine RestrictsTrivially.whiskerRight (p := p) hp.isInjectiveFibration hB (fun ⟨l⟩ => ?_) X
  have hK : IsIso (alongCorep.{u} (0 : Fin (n + 1)) l K) := isIso_alongCorep 0 l K
  have hL : IsIso (alongCorep.{u} (0 : Fin (n + 1)) l L) := isIso_alongCorep 0 l L
  let e : Arrow.mk ((rowShape (fun _ => ⦋0⦌)).map c ▷ mapSpace.uliftCorep (op l)) ≅
      Arrow.mk ((rowShape l).map (SSet.stdSimplex.{u}.obj (l 0) ◁ c)) :=
    Arrow.isoMk (@asIso _ _ _ _ (alongCorep 0 l K) hK) (@asIso _ _ _ _ (alongCorep 0 l L) hL)
      (NatTrans.ext (funext fun b => SSet.hom_ext fun m => by ext x; rfl))
  refine (restrictsTrivially_iff p _).2 fun _ _ i hi => ?_
  exact (HasLiftingProperty.iff_of_arrow_iso_left e _).2
    ((restrictsTrivially_iff p _).1 (hp.rowTrivial_whiskerLeft hB _ hc l) i hi)

end IsRightFibration

end HigherFusion.Condensation
