/-
Multiplying discs beside the marked plane up to natural equivalence.
-/
import Canon.Lemmas.FactorizationHomology.AttachmentGauge
import Canon.Lemmas.FactorizationHomology.MarkedCharts
import Canon.Lemmas.FactorizationHomology.MarkedLift

/-!
# Normalising the multiplication of discs beside the marked plane

* `FactorizationHomology.Mkd2Op.IsMulBesideLifts.long_edge`: the two triangles of marked surfaces
  have the same long edge.
* `FactorizationHomology.exists_sendsMulBesideMarkedToTensor`: a map that sends the four standard
  morphisms to morphisms isomorphic to the projections and tensor products is naturally equivalent
  to one that multiplies discs beside the marked plane by the tensor product on the nose.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

open MarkedPointSurface Mfld2Op

namespace Mkd2Op

/-- The two triangles have the same long edge. -/
theorem IsMulBesideLifts.long_edge {x y : (Mkd2Op.{w + 1}).1 _⦋2⦌} (h : IsMulBesideLifts x y) :
    (Mkd2Op.{w + 1}).1.δ 1 x = (Mkd2Op.{w + 1}).1.δ 1 y := by
  have e : forgetMarks.app _ ((Mkd2Op.{w + 1}).1.δ 1 x) =
      forgetMarks.app _ ((Mkd2Op.{w + 1}).1.δ 1 y) := by
    rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, h.1.1, h.2.1]
    exact (δ_one_triangle _ _ _).trans ((congrArg OperadicNerve.edge
      (attachMulHom_comp_forget _)).trans (δ_one_triangle _ _ _).symm)
  refine Subtype.ext (@CoherentNerve.eq_of_comp_eq _ _ _ _ _ _ _ _ _ _
    (fun A B => mono_toSSet_map_famFunctor A B) _ _ (funext fun i => ?_) e)
  obtain ⟨⟨i⟩⟩ := i
  have key : ∀ {A B : Families.{w + 1}} {G : ℕ → MarkedPointSurface.{w + 1}}, A.1 = B.1 →
      (∀ a, A.2 a = G a.val) → (∀ b, B.2 b = G b.val) → A = B := by
    rintro ⟨n, A⟩ ⟨n', B⟩ G (rfl : n = n') hA hB
    obtain rfl : A = B := funext fun a => (hA a).trans (hB a).symm
    rfl
  have hn := congrArg (fun z : (OperadicNerve (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)) _⦋1⦌ => (z.obj ⟨⟨i⟩⟩).1) e
  fin_cases i
  · exact key hn (G := fun a => if a = 0 then markedPlane else plane)
      (fun a => (h.1.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) a).trans
        (if_congr (and_iff_left (show (0 : ℕ) < 2 by decide)) rfl rfl))
      (fun a => (h.2.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) a).trans
        (if_congr (and_iff_left (show (0 : ℕ) < 1 by decide)) rfl rfl))
  · exact key hn (G := fun _ => plane)
      (fun a => (h.1.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) a).trans
        (if_neg fun c => absurd c.2 (show ¬ (2 : ℕ) < 2 by decide)))
      (fun a => (h.2.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) a).trans
        (if_neg fun c => absurd c.2 (show ¬ (2 : ℕ) < 1 by decide)))

end Mkd2Op

open PrTensor PrTensor.PrOp.Fam Bridge Mkd2Op in
/-- **The normalisation is harmless.**  If `H` sends the multiplication beside the marked plane, the
two forgettings and the multiplication of two discs to morphisms isomorphic to
`(m, a, b) ↦ (m, a ⊗ b)`, `(m, a) ↦ a`, `(m, a, b) ↦ (a, b)` and `(a, b) ↦ a ⊗ b`, a map naturally
equivalent to `H` over pointed sets has these values on the nose. -/
theorem exists_sendsMulBesideMarkedToTensor {k : Type w} [CommRing k]
    (H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrOp.{w} k) (A M : Pr.{w, w, w+1} k)
    [MonoidalCategory A.carrier]
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    {x y : (Disk2MkdOp.{w + 1}).toSSet _⦋2⦌} (hxy : IsMulBesideLifts x.1 y.1)
    {f : triple M A A ⟶ pair M A} {g : pair M A ⟶ single A}
    {f' : triple M A A ⟶ pair A A} {g' : pair A A ⟶ single A}
    (hf : H.app _ ((Disk2MkdOp.{w + 1}).toSSet.δ 2 x) = PrOp.edge f)
    (φ : actionTensorHom A M hA ⟶ f)
    (hg : H.app _ ((Disk2MkdOp.{w + 1}).toSSet.δ 0 x) = PrOp.edge g)
    (ψ : Hom.proj (pair M A) 1 ⟶ g)
    (hf' : H.app _ ((Disk2MkdOp.{w + 1}).toSSet.δ 2 y) = PrOp.edge f')
    (φ' : Hom.tripleSndThd M A A ⟶ f')
    (hg' : H.app _ ((Disk2MkdOp.{w + 1}).toSSet.δ 0 y) = PrOp.edge g')
    (ψ' : PrOp.Fam.tensorHom A hA ⟶ g') :
    ∃ H', AreNaturallyEquivalentOver (PrOp.proj.{w} k) H H' ∧
      SendsMulBesideMarkedToTensor H' A M := by
  let B := (Disk2MkdOp.{w + 1}).toSSet
  have hl : B.δ 1 x = B.δ 1 y := Subtype.ext hxy.long_edge
  -- the vertices, as faces of edges
  have v (z : B _⦋2⦌) : B.δ 0 (B.δ 2 z) = B.δ 1 (B.δ 0 z) ∧ B.δ 1 (B.δ 2 z) = B.δ 1 (B.δ 1 z) ∧
      B.δ 0 (B.δ 0 z) = B.δ 0 (B.δ 1 z) := by
    refine ⟨?_, ?_, ?_⟩
    · exact SSet.δ_comp_δ_apply (S := B) (i := (0 : Fin 2)) (j := 1) (by decide) z
    · exact SSet.δ_comp_δ_apply (S := B) (i := (1 : Fin 2)) (j := 1) (by decide) z
    · exact (SSet.δ_comp_δ_apply (S := B) (i := (0 : Fin 2)) (j := 0) (by decide) z).symm
  let e₁ : SSet.Edge (B.δ 1 (B.δ 1 x)) (B.δ 0 (B.δ 2 x)) :=
    SSet.Edge.mk (B.δ 2 x) (v x).2.1 rfl
  let e₂ : SSet.Edge (B.δ 0 (B.δ 2 x)) (B.δ 0 (B.δ 1 x)) :=
    SSet.Edge.mk (B.δ 0 x) (v x).1.symm (v x).2.2
  let e : SSet.Edge (B.δ 1 (B.δ 1 x)) (B.δ 0 (B.δ 1 x)) := SSet.Edge.mk (B.δ 1 x) rfl rfl
  let e₁' : SSet.Edge (B.δ 1 (B.δ 1 x)) (B.δ 0 (B.δ 2 y)) :=
    SSet.Edge.mk (B.δ 2 y) ((v y).2.1.trans (congrArg (B.δ 1) hl.symm)) rfl
  let e₂' : SSet.Edge (B.δ 0 (B.δ 2 y)) (B.δ 0 (B.δ 1 x)) :=
    SSet.Edge.mk (B.δ 0 y) (v y).1.symm ((v y).2.2.trans (congrArg (B.δ 0) hl.symm))
  let t : SSet.Edge.CompStruct e₁ e₂ e := SSet.Edge.CompStruct.mk x rfl rfl rfl
  let t' : SSet.Edge.CompStruct e₁' e₂' e := SSet.Edge.CompStruct.mk y rfl rfl hl.symm
  -- values at the vertices
  have hs {X Y : PrOp.Fam.{w} k} {a b : B _⦋0⦌} (E : SSet.Edge a b) {h : X ⟶ Y}
      (hE : H.app _ E.edge = PrOp.edge h) :
      H.app _ a = PrOp.vertex X ∧ H.app _ b = PrOp.vertex Y :=
    ⟨(congrArg (H.app _) E.src_eq.symm).trans ((SSet.δ_naturality_apply H 1 _).trans
        ((congrArg _ hE).trans (PrOp.δ_one_edge h))),
      (congrArg (H.app _) E.tgt_eq.symm).trans ((SSet.δ_naturality_apply H 0 _).trans
        ((congrArg _ hE).trans (PrOp.δ_zero_edge h)))⟩
  have hne {X Y : PrOp.Fam.{w} k} {a b : B _⦋0⦌} (ha : H.app _ a = PrOp.vertex X)
      (hb : H.app _ b = PrOp.vertex Y) (h : X.1 ≠ Y.1) : a ≠ b := fun e =>
    h (congrArg Sigma.fst (PrOp.vertex_injective (ha.symm.trans ((congrArg _ e).trans hb))))
  have h₁ : e₁.edge ≠ e₁'.edge := fun c => by
    have c' := (SSet.δ_naturality_apply forgetMarks 2 x.1).symm.trans
      ((congrArg (fun z : B _⦋1⦌ => forgetMarks.app _ z.1) c).trans
        (SSet.δ_naturality_apply forgetMarks 2 y.1))
    rw [hxy.1.1, hxy.2.1] at c'
    exact Mfld2Op.edge_ne_of_index_ne (f := attachMulHom (Surface.plane false))
      (g := forgetFirstHom (Surface.plane false)) (fun e => by cases congrFun (eq_of_heq e) 0)
      ((δ_two_triangle _ _ _).symm.trans (c'.trans (δ_two_triangle _ _ _)))
  have h₂ : e₂.edge ≠ e₂'.edge := fun c => by
    have c' := (SSet.δ_naturality_apply forgetMarks 0 x.1).symm.trans
      ((congrArg (fun z : B _⦋1⦌ => forgetMarks.app _ z.1) c).trans
        (SSet.δ_naturality_apply forgetMarks 0 y.1))
    rw [hxy.1.1, hxy.2.1] at c'
    exact Mfld2Op.edge_ne_of_index_ne (f := Fam.memberHom (withDisk (Surface.plane false)) 1)
      (g := Disk2Op.mulMap.toHom) (fun e => by cases congrFun (eq_of_heq e) 0)
      ((δ_zero_triangle _ _ _).symm.trans (c'.trans (δ_zero_triangle _ _ _)))
  obtain ⟨H', h, k₁, k₂⟩ := CellMap.exists_toHom_app_square H t t'
    (hne (hs e₁ hf).1 (hs e₁ hf).2 (show 3 ≠ 2 by decide))
    (hne (hs e₁' hf').1 (hs e₁' hf').2 (show 3 ≠ 2 by decide))
    (hne (hs e₂ hg).1 (hs e₂ hg).2 (show 2 ≠ 1 by decide))
    (hne (hs e₂' hg').1 (hs e₂' hg').2 (show 2 ≠ 1 by decide))
    (hne (hs e₁ hf).1 (hs e₂ hg).2 (show 3 ≠ 1 by decide)) h₁ h₂
    hf φ hg ψ hf' φ' hg' ψ' (actionTensorHom_comp_proj hA) (exists_whiskerRight_proj_eq _ _)
  exact ⟨H', h, x, y, hxy, hA, k₁, k₂⟩

end FactorizationHomology

end
