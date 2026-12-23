/-
Naturally equivalent maps that send the multiplication of discs next to a surface to a tensor
product on the nose.
-/
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.PrOperad.CellMap.Square

/-!
# The normalisation on the standard morphisms next to a surface

* `FactorizationHomology.Mfld2Op.attachMulHom_comp_forget`: forgetting the surface commutes with
  multiplying the two discs next to it.
* `PrTensor.PrOp.Fam.actionTensorHom_comp_proj`: forgetting a member commutes with the tensor
  product of the two others.
* `FactorizationHomology.exists_sendsMulBesideTo`: a map that sends the four standard
  morphisms to morphisms isomorphic to the projections and tensor products is naturally
  equivalent over pointed sets to one that sends the multiplication next to the surface to the
  tensor product on the nose.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat

noncomputable section

namespace PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]

/-- Forgetting a member commutes with the tensor product: both composites are
`(m, a, b) ↦ a ⊗ b`. -/
theorem actionTensorHom_comp_proj
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    actionTensorHom A M hA ≫ Hom.proj (pair M A) 1 =
      Hom.tripleSndThd M A A ≫ tensorHom A hA := by
  refine Subtype.ext (Prod.ext (funext fun o => ?_) rfl)
  rcases o with _ | i
  · rfl
  · fin_cases i <;> first | rfl | exact Hom.index_proj _ _ _

end PrTensor.PrOp.Fam

namespace FactorizationHomology

open OperadicNerve (edge)

namespace Mfld2Op

/-- The two composite embeddings of two discs next to `S` in one disc are equal: multiplying
and then forgetting `S` is forgetting `S` and then multiplying. -/
theorem attachMulHom_comp_forget (S : Surface.{w + 1} false) :
    attachMulHom S ≫ OperadicNerve.Fam.memberHom (withDisk S) 1 =
      forgetFirstHom S ≫ Disk2Op.mulMap.toHom := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · rfl
  · exact congrArg (fun m => Sum.inr (⟨0, m⟩ : Σ j : Fin 1, _))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact congrArg (fun m => Sum.inr (⟨0, m⟩ : Σ j : Fin 1, _))
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The edge of a morphism of families of surfaces. -/
def edgeOf {X Y : OperadicNerve.Fam (Surface.forget.{w+1} false)
      (Surface.continuous_comp.{w+1} false)} (f : X ⟶ Y) :
    SSet.Edge (OperadicNerve.vertex X) (OperadicNerve.vertex Y) :=
  SSet.Edge.mk (edge f) (OperadicNerve.δ_one_edge f) (OperadicNerve.δ_zero_edge f)

theorem vertex_ne_of_card_ne {X Y : OperadicNerve.Fam (Surface.forget.{w+1} false)
      (Surface.continuous_comp.{w+1} false)} (h : X.1 ≠ Y.1) :
    OperadicNerve.vertex X ≠ OperadicNerve.vertex Y :=
  fun e => h (congrArg Sigma.fst (OperadicNerve.vertex_injective e))

/-- Edges of morphisms with different index maps are different. -/
theorem edge_ne_of_index_ne {X Y X' Y' : OperadicNerve.Fam (Surface.forget.{w+1} false)
      (Surface.continuous_comp.{w+1} false)} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : ¬ OperadicNerve.Fam.Hom.index f ≍ OperadicNerve.Fam.Hom.index g) :
    edge f ≠ edge g := fun e => by
  have e' := (OperadicNerve.proj_app_edge f).symm.trans
    ((congrArg _ e).trans (OperadicNerve.proj_app_edge g))
  obtain ⟨m, X⟩ := X
  obtain ⟨n, Y⟩ := Y
  obtain ⟨m', X'⟩ := X'
  obtain ⟨n', Y'⟩ := Y'
  obtain rfl : m = m' := congrArg (fun F : ComposableArrows FinPtd.{w + 2} 1 => (F.obj 0).card) e'
  obtain rfl : n = n' := congrArg (fun F : ComposableArrows FinPtd.{w + 2} 1 => (F.obj 1).card) e'
  have e'' := Functor.congr_hom e' (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact h (heq_of_eq (e''.trans ((Category.id_comp _).trans (Category.comp_id _))))

end Mfld2Op

open PrTensor PrTensor.PrOp.Fam Bridge in
/-- **The normalisation is harmless.**  If `𝔽` sends the multiplication next to `S`, the two
forgettings and the multiplication of two discs to morphisms isomorphic to
`(m, a, b) ↦ (m, a ⊗ b)`, `(m, a) ↦ a`, `(m, a, b) ↦ (a, b)` and `(a, b) ↦ a ⊗ b`, a map
naturally equivalent to `𝔽` over pointed sets sends the multiplication next to `S` to the tensor
product on the nose.  No condition is asked of the isomorphisms. -/
theorem exists_sendsMulBesideTo {k : Type w} [CommRing k]
    (𝔽 : (Mfld2Op.{w+1} false).1 ⟶ PrOp.{w} k) (S : Surface.{w+1} false)
    (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    {f : triple M A A ⟶ pair M A} {g : pair M A ⟶ single A}
    {f' : triple M A A ⟶ pair A A} {g' : pair A A ⟶ single A}
    (hf : 𝔽.app _ (edge (Mfld2Op.attachMulHom S)) = PrOp.edge f)
    (φ : actionTensorHom A M hA ⟶ f)
    (hg : 𝔽.app _ (edge (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) = PrOp.edge g)
    (ψ : Hom.proj (pair M A) 1 ⟶ g)
    (hf' : 𝔽.app _ (edge (Mfld2Op.forgetFirstHom S)) = PrOp.edge f')
    (φ' : Hom.tripleSndThd M A A ⟶ f')
    (hg' : 𝔽.app _ (edge Disk2Op.mulMap.toHom) = PrOp.edge g')
    (ψ' : PrOp.Fam.tensorHom A hA ⟶ g') :
    ∃ 𝔽', AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔽 𝔽' ∧
      SendsMulBesideTo 𝔽' A M S := by
  let t : SSet.Edge.CompStruct (Mfld2Op.edgeOf (Mfld2Op.attachMulHom S))
      (Mfld2Op.edgeOf (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1))
      (Mfld2Op.edgeOf (Mfld2Op.attachMulHom S ≫
        OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) :=
    SSet.Edge.CompStruct.mk (OperadicNerve.triangle _ _ (Path.refl _))
      (OperadicNerve.δ_two_triangle ..) (OperadicNerve.δ_zero_triangle ..)
      (OperadicNerve.δ_one_triangle ..)
  let t' : SSet.Edge.CompStruct (Mfld2Op.edgeOf (Mfld2Op.forgetFirstHom S))
      (Mfld2Op.edgeOf Disk2Op.mulMap.toHom)
      (Mfld2Op.edgeOf (Mfld2Op.attachMulHom S ≫
        OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) :=
    SSet.Edge.CompStruct.mk (OperadicNerve.triangle _ _ (Path.refl _))
      (OperadicNerve.δ_two_triangle ..) (OperadicNerve.δ_zero_triangle ..)
      ((OperadicNerve.δ_one_triangle ..).trans
        (congrArg edge (Mfld2Op.attachMulHom_comp_forget S).symm))
  obtain ⟨𝔽', h, h₁, h₂⟩ := CellMap.exists_toHom_app_square 𝔽 t t'
    (Mfld2Op.vertex_ne_of_card_ne (show 3 ≠ 2 by decide))
    (Mfld2Op.vertex_ne_of_card_ne (show 3 ≠ 2 by decide))
    (Mfld2Op.vertex_ne_of_card_ne (show 2 ≠ 1 by decide))
    (Mfld2Op.vertex_ne_of_card_ne (show 2 ≠ 1 by decide))
    (Mfld2Op.vertex_ne_of_card_ne (show 3 ≠ 1 by decide))
    (Mfld2Op.edge_ne_of_index_ne (f := Mfld2Op.attachMulHom S) (g := Mfld2Op.forgetFirstHom S)
      fun e => by cases congrFun (eq_of_heq e) 0)
    (Mfld2Op.edge_ne_of_index_ne (f := OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)
      (g := Disk2Op.mulMap.toHom) fun e => by cases congrFun (eq_of_heq e) 0)
    hf φ hg ψ hf' φ' hg' ψ' (actionTensorHom_comp_proj hA)
    (exists_whiskerRight_proj_eq _ _)
  exact ⟨𝔽', h, hA, h₁, h₂⟩

end FactorizationHomology

end
