/-
The structural 2-morphisms of the operations by chosen gluings are closed under disjoint unions.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Structural
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumGluing
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Tensor

/-!
# Disjoint unions of structural 2-morphisms

A disjoint union of diffeomorphisms which extend over the bounding 3-manifolds extends, and so do
the comparisons of a disjoint union of two identities with an identity and of a disjoint union of
two composites with a composite.

## Main results

* `isGluing_homSum`: a disjoint union of two gluings of 1-morphisms is a gluing.
* `GluingData.extendsOverBounding_cylinderSumIso`,
  `GluingData.extendsOverBounding_sumGlueDiffeo`.
* `GluingData.isClosedMonoidal`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {A B C A' B' C' : Obj}

/-- A disjoint union of two gluings of 1-morphisms is a gluing of the disjoint unions. -/
theorem isGluing_homSum {f : CSig.Hom A B} {g : CSig.Hom B C} {h : CSig.Hom A C}
    {f' : CSig.Hom A' B'} {g' : CSig.Hom B' C'} {h' : CSig.Hom A' C'}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {a₁' : f'.bordism.carrier → h'.bordism.carrier} {a₂' : g'.bordism.carrier → h'.bordism.carrier}
    {k₁' : f'.bounding.carrier → h'.bounding.carrier}
    {k₂' : g'.bounding.carrier → h'.bounding.carrier}
    (hh : f.IsGluing g h a₁ a₂ k₁ k₂) (hh' : f'.IsGluing g' h' a₁' a₂' k₁' k₂') :
    (f.sum f').IsGluing (g.sum g') (h.sum h') (Sum.map a₁ a₁') (Sum.map a₂ a₂')
      (Sum.map k₁ k₁') (Sum.map k₂ k₂') := by
  obtain ⟨hS, hk, eI, eS₁, eS₂, eO⟩ := hh
  obtain ⟨hS', hk', eI', eS₁', eS₂', eO'⟩ := hh'
  refine ⟨hS.sum hS', ?_, Sum.rec (fun p => congrArg Sum.inl (eI p))
    fun p => congrArg Sum.inr (eI' p), Sum.rec (fun p => congrArg Sum.inl (eS₁ p))
    fun p => congrArg Sum.inr (eS₁' p), Sum.rec (fun p => congrArg Sum.inl (eS₂ p))
    fun p => congrArg Sum.inr (eS₂' p), Sum.rec (fun p => congrArg Sum.inl (eO p))
    fun p => congrArg Sum.inr (eO' p)⟩
  have h₁ : (f.sum f').collarOut = Manifold.sumCollar f.collarOut f'.collarOut :=
    funext fun ⟨_, p⟩ => by rcases p with p | p <;> rfl
  have h₂ : (g.sum g').collarIn = Manifold.sumCollar g.collarIn g'.collarIn :=
    funext fun ⟨_, p⟩ => by rcases p with p | p <;> rfl
  rw [h₁, h₂]
  exact IsPieceGluing.sum hk hk'

namespace GluingData

variable (G : GluingData)

/-- The comparison of a disjoint union of two cylinders with the cylinder over the disjoint union
extends over the bounding 3-manifolds. -/
theorem extendsOverBounding_cylinderSumIso (A B : Obj) :
    ExtendsOverBounding (f := (G.idData A).toHom.sum (G.idData B).toHom)
      (g := (G.idData (A.sum B)).toHom) (cylinderSumIso A.manifold B.manifold) := by
  obtain ⟨φ, c, e, hc, -, e0, e1, eS⟩ := G.isProductOver_idData A
  obtain ⟨rfl, rfl⟩ := hc.unique (isProduct_cylinderChart A.manifold)
  obtain ⟨φ', c', e', hc', -, e0', e1', eS'⟩ := G.isProductOver_idData B
  obtain ⟨rfl, rfl⟩ := hc'.unique (isProduct_cylinderChart B.manifold)
  obtain ⟨φ'', c'', e'', hc'', -, e0'', e1'', eS''⟩ := G.isProductOver_idData (A.sum B)
  obtain ⟨rfl, rfl⟩ := hc''.unique (isProduct_cylinderChart (A.sum B).manifold)
  exact isFillable_id_iff.1 (IsFillable.product
    (h := (G.idData A).toHom.sum (G.idData B).toHom) (h' := (G.idData (A.sum B)).toHom)
    (Φ₀ := id) (Φ₁ := id)
    (c := fun q => Sum.elim (fun y => Sum.inl ((cylinderDiffeomorph A.manifold).symm (q.1, y)))
      (fun y => Sum.inr ((cylinderDiffeomorph B.manifold).symm (q.1, y))) q.2)
    (c' := (cylinderDiffeomorph (A.sum B).manifold).symm)
    (Homeomorph.prodSumDistrib.trans (e.sumCongr e')) e''
    (Sum.rec (fun p => congrArg Sum.inl (e0 p)) fun p => congrArg Sum.inr (e0' p))
    (Sum.rec (fun p => congrArg Sum.inl (e1 p)) fun p => congrArg Sum.inr (e1' p))
    (fun u => Sum.rec (fun y => congrArg Sum.inl (eS u y)) fun y => congrArg Sum.inr (eS' u y))
    e0'' e1'' eS''
    (fun w => by
      rcases w with w | w
      · exact ⟨((cylinderDiffeomorph A.manifold w).1,
          Sum.inl (cylinderDiffeomorph A.manifold w).2),
          congrArg Sum.inl ((cylinderDiffeomorph A.manifold).symm_apply_apply w)⟩
      · exact ⟨((cylinderDiffeomorph B.manifold w).1,
          Sum.inr (cylinderDiffeomorph B.manifold w).2),
          congrArg Sum.inr ((cylinderDiffeomorph B.manifold).symm_apply_apply w)⟩)
    surjective_id (Homeomorph.refl _) (φ := id) (fun _ => rfl) (fun _ => rfl)
    fun u => Sum.rec
      (fun y => (cylinderSumIso_inl A.manifold B.manifold _).trans
        (congrArg (fun q : Icc (0 : ℝ) 1 × A.manifold.carrier =>
            (cylinderDiffeomorph (A.sum B).manifold).symm (q.1, Sum.inl q.2))
          ((cylinderDiffeomorph A.manifold).apply_symm_apply (u, y))))
      fun y => (cylinderSumIso_inr A.manifold B.manifold _).trans
        (congrArg (fun q : Icc (0 : ℝ) 1 × B.manifold.carrier =>
            (cylinderDiffeomorph (A.sum B).manifold).symm (q.1, Sum.inr q.2))
          ((cylinderDiffeomorph B.manifold).apply_symm_apply (u, y))))

/-- The comparison of a gluing of two disjoint unions with the disjoint union of the two gluings
extends over the bounding 3-manifolds. -/
theorem extendsOverBounding_sumGlueDiffeo (f : CSig.Hom A B) (g : CSig.Hom B C)
    (f' : CSig.Hom A' B') (g' : CSig.Hom B' C') :
    ExtendsOverBounding (f := (G.compData (f.sum f') (g.sum g')).toHom)
      (g := (G.compData f g).toHom.sum (G.compData f' g').toHom)
      (sumGlueDiffeo f.bordism f'.bordism g.bordism g'.bordism) :=
  isFillable_id_iff.1 (IsFillable.glue (G.isCollaredGluing _ _).isGluing
    (isGluing_homSum (G.isCollaredGluing f g).isGluing (G.isCollaredGluing f' g').isGluing)
    (IsFillable.refl _) (IsFillable.refl _) surjective_id
    (sumGlueDiffeo_glueL _ _ _ _) (sumGlueDiffeo_glueR _ _ _ _))

/-- **The structural 2-morphisms form a class closed under disjoint unions.** -/
theorem isClosedMonoidal (hL : IsLocal) (hN : IsNeutral) (hZ : IsZeroGluing) :
    IsClosedMonoidal G.operations fun _ _ _ _ a => IsStructuralCell a where
  toIsClosedStructural := G.isClosedStructural hL hN hZ
  classSum ha hb := by
    obtain ⟨ha0, p, hp, hpe⟩ := ha
    obtain ⟨hb0, q, hq, hqe⟩ := hb
    refine ⟨hasZeroSignature_classSum ha0 hb0, p.sum q, ?_, ?_⟩
    · rw [bordismClass_classSum, hp, hq]
      exact Class.sum_ofDiffeo p q
    · have h := (isFillable_id_iff.2 hpe).sum (isFillable_id_iff.2 hqe)
      rw [Sum.map_id_id, Sum.map_id_id] at h
      exact isFillable_id_iff.1 h
  tensorIdHom A B := ⟨G.operations.hasZeroSignature_lift _ _ _, _,
    (G.operations.bordismClass_tensorIdHom A B).trans (Oriented.CobBicat.tensorMapId_hom _ _),
    G.extendsOverBounding_cylinderSumIso A B⟩
  tensorIdInv A B := ⟨G.operations.hasZeroSignature_lift _ _ _, _,
    (G.operations.bordismClass_tensorIdInv A B).trans (Oriented.CobBicat.tensorMapId_inv _ _),
    (G.extendsOverBounding_cylinderSumIso A B).symm⟩
  tensorCompHom f g f' g' := ⟨G.operations.hasZeroSignature_lift _ _ _, _,
    (G.operations.bordismClass_tensorCompHom f g f' g').trans
      (Oriented.CobBicat.tensorMapComp_hom _ _ _ _),
    (G.extendsOverBounding_sumGlueDiffeo f g f' g').symm⟩
  tensorCompInv f g f' g' := ⟨G.operations.hasZeroSignature_lift _ _ _, _,
    (G.operations.bordismClass_tensorCompInv f g f' g').trans
      (Oriented.CobBicat.tensorMapComp_inv _ _ _ _),
    G.extendsOverBounding_sumGlueDiffeo f g f' g'⟩

end GluingData

end BordismPresentation.Signature

end
