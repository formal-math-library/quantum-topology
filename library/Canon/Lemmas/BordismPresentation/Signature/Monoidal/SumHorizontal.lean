/-
Disjoint union and horizontal composition of the operations by chosen gluings.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.LawsUnit
import Canon.Lemmas.BordismPresentation.Signature.Laws.Natural
import Canon.Lemmas.BordismPresentation.Signature.Laws.SamePieces
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumGluing
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Tensor

/-!
# Disjoint union commutes with horizontal composition

The disjoint union of two horizontal gluings is made of the disjoint unions of the pieces glued
along the disjoint union of their middle sides.  So, where signatures are local and determine the
classes, disjoint union commutes with horizontal composition by chosen gluings up to the
comparisons of composites, as soon as these extend over the bounding 3-manifolds and gluing is
neutral (`BordismPresentation.Signature.IsNeutral`).

## Main results

* `BordismPresentation.Signature.range_boundaryIncl_sum`.
* `BordismPresentation.Signature.GluingData.sum_hcomp`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

/-- The boundary of a horizontal gluing, for a disjoint union of two. -/
theorem range_boundaryIncl_sum {A B C A' B' C' : Obj} {f g : Hom A B} {h k : Hom B C}
    {f' g' : Hom A' B'} {h' k' : Hom B' C'} {fh gk : Hom A C} {fh' gk' : Hom A' C'}
    {x : TwoHom f g} {y : TwoHom h k} {z : TwoHom fh gk} {x' : TwoHom f' g'} {y' : TwoHom h' k'}
    {z' : TwoHom fh' gk'} {i : x.bounding.carrier → z.bounding.carrier}
    {j : y.bounding.carrier → z.bounding.carrier}
    {i' : x'.bounding.carrier → z'.bounding.carrier}
    {j' : y'.bounding.carrier → z'.bounding.carrier}
    (hz : range z.boundaryIncl = i '' (range (x.boundaryIncl ∘ x.inclIn) ∪ endFaces x) ∪
      j '' (endFaces y ∪ range (y.boundaryIncl ∘ y.inclOut)))
    (hz' : range z'.boundaryIncl = i' '' (range (x'.boundaryIncl ∘ x'.inclIn) ∪ endFaces x') ∪
      j' '' (endFaces y' ∪ range (y'.boundaryIncl ∘ y'.inclOut))) :
    range (z.sum z').boundaryIncl =
      Sum.map i i' '' (range ((x.sum x').boundaryIncl ∘ (x.sum x').inclIn) ∪
          endFaces (x.sum x')) ∪
        Sum.map j j' '' (endFaces (y.sum y') ∪
          range ((y.sum y').boundaryIncl ∘ (y.sum y').inclOut)) := by
  have hr : ∀ {S P Q P' Q' T : Type} (F : T → Q ⊕ Q') (e : S → T) (d : P ⊕ P' → T),
      Surjective e → Surjective d → ∀ (u : P → Q) (v : P' → Q'), (∀ p, F (d p) = Sum.map u v p) →
      range (F ∘ e) = Sum.inl '' range u ∪ Sum.inr '' range v := by
    intro S P Q P' Q' T F e d he hd u v h
    rw [he.range_comp, ← hd.range_comp F, show F ∘ d = Sum.map u v from funext h, ← range_comp,
      ← range_comp]
    exact Sum.elim_range _ _
  have hi : ∀ {P Q P' Q' : Type} (u : P → Q) (v : P' → Q') (s : Set P) (t : Set P'),
      Sum.map u v '' (Sum.inl '' s ∪ Sum.inr '' t) = Sum.inl '' (u '' s) ∪ Sum.inr '' (v '' t) :=
    fun u v s t => by simp [image_union, image_image]
  have ef : ∀ {A B A' B' : Obj} {f g : Hom A B} {f' g' : Hom A' B'} (x : TwoHom f g)
      (x' : TwoHom f' g'), endFaces (x.sum x') =
        Sum.inl '' endFaces x ∪ Sum.inr '' endFaces x' := by
    intro A B A' B' f g f' g' x x'
    have e₁ := hr ((x.sum x').boundaryIncl ∘ (x.sum x').inclSource) id id surjective_id
      surjective_id (x.boundaryIncl ∘ x.inclSource) (x'.boundaryIncl ∘ x'.inclSource)
      (Sum.rec (fun _ => rfl) fun _ => rfl)
    have e₂ := hr ((x.sum x').boundaryIncl ∘ (x.sum x').inclBordism) id id surjective_id
      surjective_id (x.boundaryIncl ∘ x.inclBordism) (x'.boundaryIncl ∘ x'.inclBordism)
      (Sum.rec (fun _ => rfl) fun _ => rfl)
    have e₃ := hr ((x.sum x').boundaryIncl ∘ (x.sum x').inclTarget) id id surjective_id
      surjective_id (x.boundaryIncl ∘ x.inclTarget) (x'.boundaryIncl ∘ x'.inclTarget)
      (Sum.rec (fun _ => rfl) fun _ => rfl)
    simp only [comp_id] at e₁ e₂ e₃
    refine (congrArg₂ (· ∪ ·) e₁ (congrArg₂ (· ∪ ·) e₂ e₃)).trans ?_
    simp only [endFaces, image_union]
    ac_rfl
  have hb := hr (z.sum z').boundaryIncl id id surjective_id surjective_id z.boundaryIncl
    z'.boundaryIncl (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hin := hr (fun q => (x.sum x').boundaryIncl (Sum.map x.inclIn x'.inclIn q))
    (cylinderPieces A.bounding.carrier A'.bounding.carrier) id (EquivLike.surjective _)
    surjective_id (x.boundaryIncl ∘ x.inclIn) (x'.boundaryIncl ∘ x'.inclIn)
    (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hout := hr (fun q => (y.sum y').boundaryIncl (Sum.map y.inclOut y'.inclOut q))
    (cylinderPieces C.bounding.reverse.carrier C'.bounding.reverse.carrier) id
    (EquivLike.surjective _) surjective_id (y.boundaryIncl ∘ y.inclOut)
    (y'.boundaryIncl ∘ y'.inclOut) (Sum.rec (fun _ => rfl) fun _ => rfl)
  refine hb.trans ?_
  rw [hz, hz', ef x x', ef y y']
  refine Eq.trans ?_ (congrArg₂ (fun s t => Sum.map i i' '' (s ∪ _) ∪ Sum.map j j' '' (_ ∪ t))
    hin hout).symm
  simp only [image_union, hi]
  ac_rfl

namespace GluingData

/-- **Disjoint union commutes with horizontal composition**, up to the comparisons of
composites. -/
theorem sum_hcomp (G : GluingData) (hL : IsLocal) (hN : IsNeutral)
    (hext : ∀ {A B C A' B' C' : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) (f' : CSig.Hom A' B')
      (g' : CSig.Hom B' C'),
      ExtendsOverBounding (f := (G.compData f g).toHom.sum (G.compData f' g').toHom)
        (g := (G.compData (f.sum f') (g.sum g')).toHom)
        (sumGlueDiffeo f.bordism f'.bordism g.bordism g'.bordism).symm)
    {A B C A' B' C' : Obj} {f g : CSig.Hom A B} {h k : CSig.Hom B C} {f' g' : CSig.Hom A' B'}
    {h' k' : CSig.Hom B' C'} (a : TwoClass f g) (b : TwoClass h k) (a' : TwoClass f' g')
    (b' : TwoClass h' k') :
    G.operations.vcomp (classSum (G.operations.hcomp a b) (G.operations.hcomp a' b'))
        (G.operations.tensorCompHom g k g' k') =
      G.operations.vcomp (G.operations.tensorCompHom f h f' h')
        (G.operations.hcomp (classSum a a') (classSum b b')) := by
  obtain ⟨x, rfl⟩ : ∃ x, TwoClass.mk x = a := Quot.exists_rep a
  obtain ⟨y, rfl⟩ : ∃ y, TwoClass.mk y = b := Quot.exists_rep b
  obtain ⟨x', rfl⟩ : ∃ x, TwoClass.mk x = a' := Quot.exists_rep a'
  obtain ⟨y', rfl⟩ : ∃ y, TwoClass.mk y = b' := Quot.exists_rep b'
  obtain ⟨z, j₁, j₂, i₁, i₂, hz⟩ := G.exists_horizontal x y
  obtain ⟨z', j₁', j₂', i₁', i₂', hz'⟩ := G.exists_horizontal x' y'
  obtain ⟨w, _, _, _, _, hw⟩ := G.exists_horizontal (x.sum x') (y.sum y')
  let pS := (sumGlueDiffeo f.bordism f'.bordism h.bordism h'.bordism).symm
  let pT := (sumGlueDiffeo g.bordism g'.bordism k.bordism k'.bordism).symm
  obtain ⟨s, hs, hs0, hsm⟩ := G.exists_rep_cyl
    ((G.compData f h).toHom.sum (G.compData f' h').toHom)
    (G.compData (f.sum f') (h.sum h')).toHom pS
  obtain ⟨t, ht, ht0, htm⟩ := G.exists_rep_cyl
    ((G.compData g k).toHom.sum (G.compData g' k').toHom)
    (G.compData (g.sum g') (k.sum k')).toHom pT
  obtain ⟨u, _, _, _, _, hu⟩ := G.exists_stacked (z.sum z') t
  obtain ⟨v, _, _, _, _, hv⟩ := G.exists_stacked s w
  have hcol : (x.sum x').collarOut =
        Manifold.sumCollar x.collarOut x'.collarOut ∘
          Prod.map id (cylinderPieces B.bounding.carrier B'.bounding.carrier) ∧
      (y.sum y').collarIn = Manifold.sumCollar y.collarIn y'.collarIn ∘
          Prod.map id (cylinderPieces B.bounding.carrier B'.bounding.carrier) := by
    constructor <;> funext ⟨_, ⟨_, p⟩⟩ <;> rcases p with p | p <;> rfl
  have hp : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (x.sum x').collarOut (y.sum y').collarIn
      (x.sum x').bounding.orientation (y.sum y').bounding.orientation
      (z.sum z').bounding.orientation (Sum.map i₁ i₁') (Sum.map i₂ i₂') := by
    rw [hcol.1, hcol.2]
    exact IsPieceGluing.comp_piece (IsPieceGluing.sum hz.bounding hz'.bounding)
      (cylinderPieces B.bounding.carrier B'.bounding.carrier)
  obtain ⟨ψ, Φ, ε, hψ, htr, hε, hin, hout, hsrc, htgt⟩ := exists_transports_of_pieces
    (z := z.sum z') (hz.bordism.sum hz'.bordism) hp
    (fun p => by rcases p with p | p <;>
      [exact congrArg Sum.inl (hz.bordism_left p); exact congrArg Sum.inr (hz'.bordism_left p)])
    (fun p => by rcases p with p | p <;>
      [exact congrArg Sum.inl (hz.bordism_right p); exact congrArg Sum.inr (hz'.bordism_right p)])
    (range_boundaryIncl_sum hz.range_boundaryIncl hz'.range_boundaryIncl) hw
  have back : ∀ {M N : ClosedOrientedManifold 1} {S T : BordismB M N} (p : CollarDiffeo S T)
      {a : S.carrier} {b : T.carrier}, p a = b → p.symm b = a := fun p _ _ e =>
    (congrArg p.symm e.symm).trans (p.toDiffeomorph.symm_apply_apply _)
  calc _ = G.operations.vcomp (TwoClass.mk (z.sum z')) (TwoClass.mk t) :=
        congrArg₂ G.operations.vcomp ((congrArg₂ classSum (G.hcomp_mk hL hz)
          (G.hcomp_mk hL hz')).trans (classSum_mk (hL.determine _ _) z z')) ht.symm
    _ = TwoClass.mk u := G.vcomp_mk hL hu
    _ = TwoClass.mk v := mk_eq_mk_of_transports_cylinders (hL.determine _ _) hψ htr hε
        (hsrc pS (fun q => back _ (sumGlueDiffeo_glueL _ _ _ _ q))
          fun q => back _ (sumGlueDiffeo_glueR _ _ _ _ q))
        (htgt pT (fun q => back _ (sumGlueDiffeo_glueL _ _ _ _ q))
          fun q => back _ (sumGlueDiffeo_glueR _ _ _ _ q))
        hin hout ((congrArg TwoClass.bordismClass hs).trans (G.operations.bordismClass_cyl _ _ _))
        ((congrArg TwoClass.bordismClass ht).trans (G.operations.bordismClass_cyl _ _ _)) hu hv
        (hN.stacked_left hu ((hext g k g' k').isGood htm).2 ht0)
        (hN.stacked_right hv ((hext f h f' h').isGood hsm).1 hs0)
    _ = G.operations.vcomp (TwoClass.mk s) (TwoClass.mk w) := (G.vcomp_mk hL hv).symm
    _ = _ := congrArg₂ G.operations.vcomp hs ((congrArg₂ G.operations.hcomp
        (classSum_mk (hL.determine _ _) x x') (classSum_mk (hL.determine _ _) y y')).trans
          (G.hcomp_mk hL hw)).symm

end GluingData

end BordismPresentation.Signature

end
