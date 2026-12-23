import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.CompactObjects.EdgeCocone
import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Chain

/-!
# Sequences in a filtered diagram factored through a class of compact objects

Let `p : J ⟶ A` be a small filtered diagram of compact objects with a colimit cocone, every leg
of which factors, in the homotopy category, through a compact object in a class `Q`.  Then every
vertex of `J` starts a sequence in `J` whose image alternates with objects of `Q`, so that the
colimit of the image of the sequence is a colimit of objects of `Q`.  This replaces the accessible
fibre products of Lurie, *Higher topos theory*, Proposition 5.4.6.6.

## Main results

* `SSet.exists_common_of_eqvGen`: related factorisations agree at a later vertex.
* `InfinityCat.exists_sequence_factored`: the sequence.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

variable {K X : SSet.{u}} [Quasicategory X] {p : K ⟶ X} {x : X _⦋0⦌} {κ : Cardinal.{w}}

/-- The class of a composite edge. -/
theorem edgeClass_comp {a b c : X _⦋0⦌} {d : Edge a b} {e : Edge b c} {f : Edge a c}
    (s : Edge.CompStruct d e f) : edgeClass d ≫ edgeClass e = edgeClass f :=
  (InfinityCat.TwoCells.nonempty_compStruct_iff d e f).1 ⟨s⟩

/-- Factorisations through a filtered diagram that are related along its edges agree at a later
vertex. -/
theorem exists_common_of_eqvGen (hK : IsCardinalFiltered.{w} κ K) (hκ : κ.IsRegular)
    {a b : Σ k : K _⦋0⦌, Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x ⟶
      Truncated.HomotopyCategory.mk (p.app _ k)} (h : Relation.EqvGen (LegStep p x) a b) :
    ∃ (d : K _⦋0⦌) (f : Edge a.1 d) (g : Edge b.1 d),
      a.2 ≫ edgeClass (f.map p) = b.2 ≫ edgeClass (g.map p) := by
  have : Quasicategory K := hK.1
  induction h with
  | rel a b h =>
    obtain ⟨e, he⟩ := h
    refine ⟨b.1, e, Edge.id b.1, ?_⟩
    rw [he]
    exact ((congrArg (b.2 ≫ ·) (show edgeClass ((Edge.id b.1).map p) = 𝟙 _ by
      rw [Edge.map_id]; exact Truncated.HomotopyCategory.homMk_id _)).trans
        (Category.comp_id _)).symm
  | refl a => exact ⟨a.1, Edge.id _, Edge.id _, rfl⟩
  | symm a b _ ih =>
    obtain ⟨d, f, g, h⟩ := ih
    exact ⟨d, g, f, h.symm⟩
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨d₁, f₁, g₁, h₁⟩ := ih₁
    obtain ⟨d₂, f₂, g₂, h₂⟩ := ih₂
    obtain ⟨z, e', l, hl⟩ := hK.exists_cocone_star hκ (ι := Bool)
      (hasCardinalLT_of_finite _ κ hκ.aleph0_le) b.1 (fun c => cond c d₂ d₁)
      (fun c => match c with
        | false => g₁
        | true => f₂)
    obtain ⟨F, ⟨sF⟩⟩ := InfinityCat.exists_compStruct f₁ (l false)
    obtain ⟨G, ⟨sG⟩⟩ := InfinityCat.exists_compStruct g₂ (l true)
    refine ⟨z, F, G, ?_⟩
    rw [← edgeClass_comp (sF.map p), ← edgeClass_comp (sG.map p), ← Category.assoc, h₁,
      Category.assoc, edgeClass_comp ((hl false).some.map p), ← edgeClass_comp ((hl true).some.map p),
      ← Category.assoc, h₂, Category.assoc]

end SSet

namespace InfinityCat

variable {J A : SSet.{u}} [Quasicategory A] {p : J ⟶ A} {κ : Cardinal.{w}}

/-- An edge of the shape whose image factors through an object of `Q`. -/
theorem exists_edge_factored [∀ n, Small.{w} (J.obj n)] (hJ : IsCardinalFiltered.{w} κ J)
    (hκ : κ.IsRegular) {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c)
    {Q : Set (A _⦋0⦌)} {k : J _⦋0⦌} (hk : IsCardinalCompact.{w} κ (p.app _ k))
    (hQ : ∃ a ∈ Q, IsCardinalCompact.{w} κ a ∧
      ∃ (α : Truncated.HomotopyCategory.mk (V := (truncation 2).obj A) (p.app _ k) ⟶
          Truncated.HomotopyCategory.mk a) (β : Truncated.HomotopyCategory.mk (V := (truncation 2).obj A) a ⟶
          Truncated.HomotopyCategory.mk (coconeApex c)), α ≫ β = edgeClass (coconeLeg c k)) :
    ∃ (k' : J _⦋0⦌) (e : Edge k k') (a : A _⦋0⦌) (u : Edge (p.app _ k) a)
      (v : Edge a (p.app _ k')), a ∈ Q ∧ Nonempty (Edge.CompStruct u v (e.map p)) := by
  obtain ⟨a, haQ, ha, α, β, hαβ⟩ := hQ
  obtain ⟨k₁, γ, hγ⟩ := ha.exists_coconeLeg_factor hJ hc k β
  have h := hk.eqvGen_of_coconeLeg_eq hJ hc (hJ.exists_join hκ.aleph0_le) (α := 𝟙 _)
    (β := α ≫ γ) (k := k) (k' := k₁) (by rw [Category.id_comp, Category.assoc, hγ, hαβ])
  obtain ⟨d, f, g, hfg⟩ := exists_common_of_eqvGen hJ hκ h
  rw [Category.id_comp, Category.assoc] at hfg
  obtain ⟨u, hu⟩ := TwoCells.exists_homMk_eq α
  obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq (γ ≫ edgeClass (g.map p))
  refine ⟨d, f, a, u, v, haQ, (TwoCells.nonempty_compStruct_iff u v (f.map p)).2 ?_⟩
  rw [hu, hv]
  exact hfg.symm

/-- **Sequences factored through a class of compact objects.**  If every leg of a colimit cocone
on a small filtered diagram of compact objects factors through a compact object of `Q`, every
vertex starts a sequence in the shape whose image has, as a colimit, a colimit of objects
of `Q`. -/
theorem exists_sequence_factored [∀ n, Small.{w} (J.obj n)] (hJ : IsCardinalFiltered.{w} κ J)
    (hκ : κ.IsRegular) {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c)
    {Q : Set (A _⦋0⦌)} (hp : ∀ k : J _⦋0⦌, IsCardinalCompact.{w} κ (p.app _ k))
    (hfac : ∀ k : J _⦋0⦌, ∃ a ∈ Q, IsCardinalCompact.{w} κ a ∧
      ∃ (α : Truncated.HomotopyCategory.mk (V := (truncation 2).obj A) (p.app _ k) ⟶
          Truncated.HomotopyCategory.mk a) (β : Truncated.HomotopyCategory.mk (V := (truncation 2).obj A) a ⟶
          Truncated.HomotopyCategory.mk (coconeApex c)), α ≫ β = edgeClass (coconeLeg c k))
    (hcolim : HasColimitsOfShape natNerve.{u} A)
    (hQ : ∀ (h : natNerve.{u} ⊗ Δ[1] ⟶ A) (y : A _⦋0⦌), IsColimitCocone h y →
      (∀ n, (ι₀ ≫ h).app _ (natVertex n) ∈ Q) → y ∈ Q) (k₀ : J _⦋0⦌) :
    ∃ m : natNerve.{u} ⟶ J, m.app _ (natVertex 0) = k₀ ∧
      ∃ (h : natNerve.{u} ⊗ Δ[1] ⟶ A) (y : A _⦋0⦌),
        ι₀ ≫ h = m ≫ p ∧ IsColimitCocone h y ∧ y ∈ Q := by
  have : Quasicategory J := hJ.1
  choose next e a u v haQ hs using fun k => exists_edge_factored hJ hκ hc (hp k) (hfac k)
  let x : ℕ → J _⦋0⦌ := fun n => Nat.rec k₀ (fun _ k => next k) n
  obtain ⟨m, b, hmb, hm, hb⟩ := exists_interleaving p x (fun n => e (x n)) (fun n => a (x n))
    (fun n => u (x n)) (fun n => v (x n)) fun n => (hs (x n)).some
  obtain ⟨C, z, hC₀, hC⟩ := hcolim b
  obtain ⟨hC₁, -⟩ := id hC
  refine ⟨m, hm 0, nerveMap evens ▷ Δ[1] ≫ C, z, by rw [ι₀_comp_assoc, hC₀, hmb],
    (isCofinal_evens.isColimitCocone_precomp_iff hC₁).2 hC,
    hQ (nerveMap odds ▷ Δ[1] ≫ C) z ((isCofinal_odds.isColimitCocone_precomp_iff hC₁).2 hC)
      fun n => ?_⟩
  rw [ι₀_comp_assoc, hC₀]
  exact Eq.subst (motive := fun t => t ∈ Q) (hb n).symm (haQ (x n))

end InfinityCat
