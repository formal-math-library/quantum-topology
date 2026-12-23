/-
Colouring sums of drawings of coloured links.
-/
import Canon.Bridge.Proofs.CGP.Exists.GraphLift
import Canon.Bridge.Proofs.CGP.State.Recolour.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ColourInvariance
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.LoopLink
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn

/-!
# Colouring sums of drawings of coloured links

Let the components of a framed link carry different colours from any set.  A diagram on labels
that is drawn, in these colours, by a graph isotopic to the link is labelled by components, and
its weighted sum over colourings is that of every diagram of the link.

## Main results

* `Canon.isComponentLabelled_of_isIsotopic_of_isDrawing`
* `Canon.colouringSum_eq_of_isIsotopic_of_isDrawing`
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

open SlicedTangle (NoCoupon Slice noCouponMap eval_colourStrands)
open Skein (IsDrawing RibbonPicture)

universe w v u

variable {κ : Type}

/-- For a slice without coupons a change of colours only recolours strands. -/
private theorem Slice.mapColours_eq_colourStrands' {κ κ' : Type} (f : κ → κ')
    (x : Slice κ (NoCoupon κ)) :
    (x.mapColours f (fun {_ _} box => box.elim) : Slice κ' (NoCoupon κ')) = x.colourStrands f := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact box.elim
  | _ => rfl

/-- For a closed tangle without coupons a change of colours only recolours strands. -/
private theorem mapColours_eq_colourStrands' {κ κ' : Type} (f : κ → κ')
    (d : SlicedTangle κ (NoCoupon κ) [] []) :
    (d.mapColours f (fun {_ _} box => box.elim) : SlicedTangle κ' (NoCoupon κ') [] []) =
      d.colourStrands f :=
  SlicedTangle.ext (List.map_congr_left fun x _ => Slice.mapColours_eq_colourStrands' f x)

variable {F : SpatialFramedLink} {m : ℕ} {σ : Fin m ≃ Fin F.numComponents}
  {E : Fin F.numComponents → κ} {D : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}
  {K : ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- A diagram drawn in different colours by a graph isotopic to a link is labelled by its
components. -/
theorem isComponentLabelled_of_isIsotopic_of_isDrawing (hE : Injective E)
    (hK : (F.toFramedLink.toRibbonGraph E).IsIsotopic K)
    (hd : IsDrawing (RibbonPicture.ofGraph K.1)
      (D.colourStrands (E ∘ σ) : SlicedTangle κ (NoCoupon κ) [] [])) :
    D.IsComponentLabelled := by
  obtain ⟨h0, τ, hτ, -⟩ := Skein.exists_isIsotopicVia_loopLink hK
  have hnoEdge : K.1.numEdges = 0 := h0.symm
  have hcol : ∀ j, K.1.loopColour j = E (τ.symm j) := fun j => by
    conv_lhs => rw [← τ.apply_symm_apply j, hτ]
    rfl
  have hinj : Injective (E ∘ σ) := hE.comp σ.injective
  refine SlicedTangle.isComponentLabelled_of_isConnected D (fun i => ?_) fun i => ?_
  · obtain ⟨x, hx, a, ha, e⟩ :=
      Skein.RibbonLevel.exists_end_of_isDrawing hd (.inl (τ (σ i)))
    rw [show K.1.strandColour (.inl (τ (σ i))) = (E ∘ σ) i from hτ _] at e
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨y, hy, b, hb, hinj e⟩
  · have hc := Skein.RibbonLevel.isConnected_coloured_of_isDrawing hd ((E ∘ σ) i) ?_
    · rw [← mapColours_eq_colourStrands', SlicedTangle.drawnStrands_mapColours] at hc
      convert hc using 1
      ext p
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨v, _, hv, rfl⟩
      · rintro ⟨v, ⟨c, q⟩, hq, e⟩
        obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
        obtain rfl := hinj e₁
        exact ⟨v, hq⟩
    · have hset : {p | ∃ e, K.1.strandColour e = (E ∘ σ) i ∧ p ∈ K.1.curve e '' K.1.domain e} =
          K.1.curve (.inl (τ (σ i))) '' univ := by
        ext p
        refine ⟨?_, fun hp => ⟨.inl (τ (σ i)), hτ _, hp⟩⟩
        rintro ⟨e | e, he, hp⟩
        · obtain rfl : e = τ (σ i) := τ.symm_apply_eq.1 (hE ((hcol e).symm.trans he))
          exact hp
        · exact (Fin.cast hnoEdge e).elim0
      rw [hset]
      exact isConnected_univ.image _
        ((Skein.loopLink K.1).smooth (τ (σ i))).continuous.continuousOn

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [Finite (SimpleClass C)] [IsFusionCategory k C]

/-- **Drawings of coloured links compute the weighted sum.** -/
theorem colouringSum_eq_of_isIsotopic_of_isDrawing {n : ℕ}
    {d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []} (hdl : d.IsComponentLabelled)
    (hrep : d.linkDiagram.RepresentsFramed F) (hE : Injective E)
    (hK : (F.toFramedLink.toRibbonGraph E).IsIsotopic K)
    (hd : IsDrawing (RibbonPicture.ofGraph K.1)
      (D.colourStrands (E ∘ σ) : SlicedTangle κ (NoCoupon κ) [] []))
    (hD : D.IsComponentLabelled) :
    colouringSum k C D hD = colouringSum k C d hdl := by
  obtain ⟨T, d₀, hT, hd₀, hnum⟩ := F.exists_isIsotopic_isDrawing_isNumberedDiagram
  rw [colouringSum_eq_of_representsFramed k C hdl hnum.isComponentLabelled hrep
    hnum.representsFramed]
  have hTK : (T.substitute E fun {_ _} box => box.elim).IsIsotopic K := by
    refine (hT.substitute.symm _ _).trans _ _ _ (.trans _ _ _ ?_ hK)
    exact ClosedEmbeddedRibbonGraph.IsIsotopic.of_hasPieces
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl,
      fun i => i.elim0, fun c => c.elim0, fun _ _ => rfl, fun i => i.elim0, fun c => c.elim0⟩
  refine (Fintype.sum_equiv (σ.arrowCongr (Equiv.refl _)) _ _ fun c => ?_ :
    colouringSum k C D hD = colouringSum k C d₀ hnum.isComponentLabelled)
  refine congrArg₂ (· * ·) (Fintype.prod_equiv σ _ _ fun i => by simp) (congrArg _ ?_)
  let c' : Fin F.numComponents → SimpleClass C := σ.arrowCongr (Equiv.refl _) c
  let G : κ → C := Function.extend E (fun i => (c' i).rep) fun _ => 𝟙_ C
  have hG : ∀ i, G (E i) = (c' i).rep := fun i => hE.extend_apply _ _ i
  -- both drawings coloured by the objects of the category
  have hd₁ := (hd₀.mapColours (f := E) (Coupon' := NoCoupon κ)
    (g := fun {_ _} box => box.elim)).mapColours (f := G) (Coupon' := CouponColour C)
    (g := fun {_ _} box => box.elim)
  have hd₂ := hd.mapColours (f := G) (Coupon' := CouponColour C) (g := fun {_ _} box => box.elim)
  rw [← RibbonPicture.ofGraph_substitute, ← RibbonPicture.ofGraph_substitute] at hd₁
  rw [← RibbonPicture.ofGraph_substitute] at hd₂
  have hequiv := Skein.RibbonLevel.equivalent_of_isIsotopic_of_isDrawing (hTK.substitute) hd₁ hd₂
  have h := SlicedTangle.eval_eq_of_equivalent (SlicedTangle.respectsCouponMoves id
    (fun ⦃_ _⦄ (box : CouponColour C _ _) => box)) hequiv
  have heval : ∀ x : SlicedTangle κ (NoCoupon κ) [] [],
      x.eval G (noCouponMap G) = (x.mapColours G fun {_ _} box => box.elim :
        SlicedTangle C (CouponColour C) [] []).eval id
          (fun ⦃_ _⦄ (box : CouponColour C _ _) => box) := fun x => by
    have e := SlicedTangle.eval_mapColours (F := G) (F' := id) (f := G) (G := noCouponMap G)
      (G' := fun ⦃_ _⦄ (box : CouponColour C _ _) => box)
      (g := fun {_ _} box => box.elim) (fun _ => Iso.refl _)
      (fun _ _ box => box.elim) x
    exact ((Category.comp_id _).symm.trans e).trans (Category.id_comp _)
  rw [← heval, ← heval, mapColours_eq_colourStrands', eval_colourStrands,
    eval_colourStrands] at h
  have hc : (fun i => G (E i)) = fun i => (c' i).rep := funext hG
  have hcσ : (fun i => G ((E ∘ σ) i)) = fun i => (c i).rep := funext fun i => by
    simp [hG, c']
  rw [hc, hcσ] at h
  exact h.symm

end Canon

end
