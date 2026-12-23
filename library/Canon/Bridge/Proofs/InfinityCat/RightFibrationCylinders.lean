/-
Cocones with one image under a right fibration.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.InfinityCat.TrivialFibrationColimits

/-!
# Cocones with one image under a right fibration

Two cocones with the same vertex and the same image under a right fibration are joined by a
homotopy over the base that fixes the vertex.  Its tracks are equivalences, as a right fibration
is conservative, so the images of the two under any map are colimit cocones together.

## Main results

* `SSet.IsColimitCylinder.comp_iff_of_rightFibration`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

universe u

noncomputable section

namespace SSet

/-- The images of two cocones with one vertex and one image under a right fibration are colimit
cocones together. -/
theorem IsColimitCylinder.comp_iff_of_rightFibration {K U S X : SSet.{u}} [Quasicategory U]
    [Quasicategory X] {π : U ⟶ S} (hπ : IsRightFibration π) {c c' : K ⊗ Δ[1] ⟶ U}
    (h : c ≫ π = c' ≫ π) {x : U _⦋0⦌} (hc : ι₁ ≫ c = SSet.const x)
    (hc' : ι₁ ≫ c' = SSet.const x) (G : U ⟶ X) :
    IsColimitCylinder (c ≫ G) (G.app _ x) ↔ IsColimitCylinder (c' ≫ G) (G.app _ x) := by
  let P := ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd K Δ[1]) : (K ⊗ Δ[1]).Subcomplex)
  obtain ⟨T, hT, hTP, hT₁⟩ := InfinityCat.exists_homotopy_lift hπ P.ι
    (fst _ _ ▷ Δ[1] ≫ c ≫ π) (glueEnds c c') (fst _ _ ≫ ι₁ ≫ c)
    (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
      fun (z : ((P : SSet.{u}) ⊗ Δ[1]).obj m) => by
      show π.app m (if stdSimplex.asOrderHom z.1.1.2 0 = 0
          then c.app m ((z.1.1.1, z.2) : (K ⊗ Δ[1]).obj m)
          else c'.app m ((z.1.1.1, z.2) : (K ⊗ Δ[1]).obj m)) = _
      split
      · rfl
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m)
          ((z.1.1.1, z.2) : (K ⊗ Δ[1]).obj m)).symm)
    (by rw [ι₁_comp_assoc, Category.assoc, Category.assoc])
    (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun (z : (P : SSet.{u}).obj m) => by
      show (ι₁ ≫ c).app m z.1.1 =
        if stdSimplex.asOrderHom z.1.2 0 = 0 then (ι₁ ≫ c).app m z.1.1
          else (ι₁ ≫ c').app m z.1.1
      rw [hc, hc']
      split <;> rfl)
  have mem : ∀ (j : Fin 2) (m) (y : K.obj m),
      ((y, (SSet.const (stdSimplex.obj₀Equiv.symm j) : K ⟶ Δ[1]).app m y) :
        (K ⊗ Δ[1]).obj m) ∈ P.obj m := by
    intro j m y hsurj
    obtain ⟨a, ha⟩ := hsurj (if j = 0 then 1 else 0)
    replace ha : j = if j = 0 then 1 else 0 := ha
    fin_cases j <;> simp at ha
  let W : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ U :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫ T
  have hW : ∀ (j : Fin 2) (m) (y : (K ⊗ Δ[1]).obj m),
      W.app m (y, (SSet.const (stdSimplex.obj₀Equiv.symm j) : K ⊗ Δ[1] ⟶ Δ[1]).app m y) =
        if j = 0 then c.app m y else c'.app m y := fun j m y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hTP m)
      ((⟨_, mem j m y.1⟩, y.2) : ((P : SSet.{u}) ⊗ Δ[1]).obj m)
  have h₀ : ι₀ ≫ W = c := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y =>
    (hW 0 m y).trans (if_pos rfl)
  have h₁ : ι₁ ≫ W = c' := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y =>
    (hW 1 m y).trans (if_neg (by decide))
  let L : Homotopy (c ≫ G) (c' ≫ G) := Homotopy.ofCylinder (W ≫ G)
    (by rw [← Category.assoc, h₀]) (by rw [← Category.assoc, h₁])
  have hend : ι₁ ▷ Δ[1] ≫ W = SSet.const x := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun (y : (K ⊗ Δ[1]).obj m) => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hT₁ m) y).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hc m) y.1)
  refine iff_of_homotopy L (fun v => ?_) (Edge.id _)
    (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (Edge.id_edge _).symm (isEquivalenceEdge_σ _)) ?_
  · let e : Edge _ _ := Edge.mk' (W.app (op ⦋1⦌) ((K ⊗ Δ[1]).σ 0 v, stdSimplex.objMk₁ 1))
    have he : π.app _ e.edge = S.σ 0 (π.app _ (c.app _ v)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hT (op ⦋1⦌)) _).trans
        ((congrArg (π.app _) (NatTrans.naturality_apply c (SimplexCategory.σ 0).op v)).trans
          (NatTrans.naturality_apply π (SimplexCategory.σ 0).op _))
    have hπ' : IsRightFibration_o π := fun n i hi => ⟨fun {f g} sq =>
      let ⟨σ, hσ₁, hσ₂⟩ := hπ n i hi f g sq.w; ⟨⟨⟨σ, hσ₁, hσ₂⟩⟩⟩⟩
    obtain ⟨I⟩ := hπ'.isEquivalenceEdge_of_map e
      (isEquivalenceEdge_of_edge_eq (e := Edge.mk' (S.σ 0 (π.app _ (c.app _ v)))) he.symm
        (isEquivalenceEdge_σ _))
    exact isEquivalenceEdge_of_edge_eq (e := e.map G) rfl ⟨I.map G⟩
  · show ι₁ ▷ Δ[1] ≫ W ≫ G = _
    rw [reassoc_of% hend, const_comp]
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_
    show X.map _ (G.app _ x) = X.map (stdSimplex.objEquiv p.2).op (X.map _ (G.app _ x))
    rw [← Functor.map_comp_apply]
    exact congrArg (fun θ => X.map θ (G.app _ x)) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

end SSet

end
