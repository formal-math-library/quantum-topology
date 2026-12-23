/-
Classes with a product shape over halves of a surface are mapping cylinders.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.Pairs
import Canon.Lemmas.BordismPresentation.Model.Proofs.HalvesOfDiffeo

/-!
# Product shapes with halves

The criterion of `BordismPresentation.Model.exists_isotopic_ofDiffeo_of_halves` for a shape whose
space is
the product of the segment and a surface `F` made of two discs along arcs: the balls are the
products with the two halves and the squares those with the arcs.

## Main results

* `BordismPresentation.Model.isBallPair_univ_prod`: the product of the segment and a ball.
* `BordismPresentation.Model.exists_isotopic_ofDiffeo_of_productHalves`: the criterion.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Metric Module Manifold Topology BordismB BordismB.TwoBordism BallCut

noncomputable section

namespace BordismPresentation.Model

/-- The product of the segment and a ball is a ball of one dimension more, whose sphere is the
bottom, the top and the side. -/
theorem isBallPair_univ_prod {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A T : Set Y}
    (hdim : finrank ℝ E = finrank ℝ F + 1) (h : IsBallPair F A T) :
    IsBallPair E ((univ : Set I) ×ˢ A) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ T} := by
  obtain ⟨a, ha⟩ := h
  let Q : C(closedBall (0 : F) 1 × I, I × Y) := ⟨fun p => (p.2, a.symm p.1),
    continuous_snd.prodMk
      (continuous_subtype_val.comp (a.symm.continuous.comp continuous_fst))⟩
  have hQ : Injective Q := fun p q h' => Prod.ext
    (a.symm.injective (Subtype.ext (congrArg Prod.snd h' :))) (congrArg Prod.fst h' :)
  obtain ⟨c, hc⟩ := Fill.isBallPair_pinched (E := E) hdim (K := (∅ : Set F)) isClosed_empty
    (empty_subset _) Q (fun p q => by simp [hQ.eq_iff])
  have hrange : range Q = (univ : Set I) ×ˢ A := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨mem_univ _, congrArg Prod.snd hp ▸ (a.symm p.1).2⟩
    · rintro ⟨-, hy⟩
      exact ⟨(a ⟨y, hy⟩, t), Prod.ext rfl (congrArg Subtype.val (a.symm_apply_apply _))⟩
  refine ⟨(Homeomorph.setCongr hrange.symm).trans c, fun x => (Iff.trans ?_ (hc _))⟩
  obtain ⟨⟨t, y⟩, ht, hy⟩ := x
  constructor
  · intro h'
    exact ⟨(a ⟨y, hy⟩, t), h'.imp_right fun h'' => h''.imp_right fun hT => (ha ⟨y, hy⟩).1 hT,
      Prod.ext rfl (congrArg Subtype.val (a.symm_apply_apply _))⟩
  · rintro ⟨p, hp, he⟩
    change Q p = (t, y) at he
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he.symm
    exact hp.imp_right fun h'' => h''.imp_right fun hT =>
      (ha (a.symm p.1)).2 (by rwa [a.apply_symm_apply])

variable {M N : ClosedOrientedManifold 1} {S T : BordismB M N}

/-- **A class with a product shape over halves is a mapping cylinder.**  The space of the shape
is `[0, 1] × F`; source and sides lie in the frontier, over the halves and arcs of `F` which
correspond to those of `S`.  The inverse of the isomorphism is isotopic, keeping the ends, to a
map `g` which carries the points of the target over `F' b` into `X' b`. -/
theorem exists_isotopic_ofDiffeo_of_productHalves {a : Class S T} {Q : CellShape S T}
    (ha : HasShape a Q)
    {F : Type} [TopologicalSpace F] [T2Space F] (θ : Q.carrier ≃ₜ I × F) (BF : Set F)
    {κ : Type*} [Finite κ] (X' : Bool → Set S.carrier) (e : κ → Set S.carrier)
    (F' : Bool → Set F) (arc : κ → Set F)
    (hXcover : X' true ∪ X' false = univ) (hXmeet : X' true ∩ X' false = ⋃ k, e k)
    (hX : ∀ b, IsBallPair ℂ (X' b)
      ((range fun z => endsCollar S (halfLineMk 0, z)) ∪ X' (!b)))
    (he : ∀ k, IsBallPair ℝ (e k) (range fun z => endsCollar S (halfLineMk 0, z)))
    (hFcover : F' true ∪ F' false = univ) (hFmeet : F' true ∩ F' false = ⋃ k, arc k)
    (hdisj : Pairwise fun j k => Disjoint (arc j) (arc k))
    (hF : ∀ b, IsBallPair ℂ (F' b) (BF ∪ F' (!b))) (harc : ∀ k, IsBallPair ℝ (arc k) BF)
    (hfrontS : ∀ x, (θ (Q.src x)).1 = 0 ∨ (θ (Q.src x)).1 = 1 ∨ (θ (Q.src x)).2 ∈ BF)
    (hfrontE : ∀ c, (θ (Q.sides c)).1 = 0 ∨ (θ (Q.sides c)).1 = 1 ∨ (θ (Q.sides c)).2 ∈ BF)
    (hsrc : ∀ b x, (θ (Q.src x)).2 ∈ F' b ↔ x ∈ X' b)
    (hsides : ∀ b u z, (θ (Q.sides (u, z))).2 ∈ F' b ↔ endsCollar S (halfLineMk 0, z) ∈ X' b)
    (hsrcR : ∀ k, ∀ x ∈ e k, (θ (Q.src x)).2 ∈ arc k)
    (hsidesR : ∀ k u z, endsCollar S (halfLineMk 0, z) ∈ e k →
      (θ (Q.sides (u, z))).2 ∈ arc k) :
    ∃ (p : CollarDiffeo S T) (g : T.carrier → S.carrier), a = Class.ofDiffeo p ∧
      IsotopicToInverse g p ∧ ∀ b q, g q ∈ X' b ↔ (θ (Q.tgt q)).2 ∈ F' b := by
  have hcompl : ∀ (b : Bool) (k : κ), arc k ⊆ F' b ∩ F' (!b) := fun b k y hy => by
    have hy' : y ∈ F' true ∩ F' false := hFmeet ▸ mem_iUnion.2 ⟨k, hy⟩
    cases b
    exacts [⟨hy'.2, hy'.1⟩, hy']
  refine (exists_isotopic_ofDiffeo_of_halves ha X' e (fun b => θ ⁻¹' (univ ×ˢ F' b))
    (fun b => θ ⁻¹' {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ BF ∪ F' (!b)})
    (fun k => θ ⁻¹' (univ ×ˢ arc k))
    (fun k => θ ⁻¹' {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ BF}) hXcover hXmeet hX he ?_ ?_ ?_
    (fun b => ?_) (fun k => ?_) (fun b k z hz => .inr (.inr (.inr (hcompl b k hz.2).2)))
    (fun b x => ⟨fun h => (hsrc b x).1 h.2, fun h => ⟨mem_univ _, (hsrc b x).2 h⟩⟩)
    (fun b u z => ⟨fun h => (hsides b u z).1 h.2, fun h => ⟨mem_univ _, (hsides b u z).2 h⟩⟩)
    (fun b x _ => (hfrontS x).imp_right fun h => h.imp_right .inl)
    (fun b u z _ => (hfrontE (u, z)).imp_right fun h => h.imp_right .inl)
    (fun k x hx => ⟨⟨mem_univ _, hsrcR k x hx⟩, hfrontS x⟩)
    (fun k u z hz => ⟨⟨mem_univ _, hsidesR k u z hz⟩, hfrontE (u, z)⟩)).imp
      fun p => Exists.imp fun g h => ⟨h.1, h.2.1, fun b q => (h.2.2 b q).trans
        ⟨fun h' => h'.2, fun h' => ⟨mem_univ _, h'⟩⟩⟩
  · rw [← preimage_union, ← prod_union, hFcover, univ_prod_univ, preimage_univ]
  · rw [← preimage_inter, ← prod_inter, hFmeet, prod_iUnion, preimage_iUnion]
  · intro j k hjk
    exact (Set.disjoint_prod.2 (.inr (hdisj hjk))).preimage θ
  · have h := (isBallPair_univ_prod (E := EuclideanSpace ℝ (Fin 3))
      (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex]) (hF b)).image θ.symm
    rwa [θ.image_symm] at h
  · have h := (isBallPair_univ_prod (E := ℂ)
      (by rw [Complex.finrank_real_complex, finrank_self]) (harc k)).image θ.symm
    rwa [θ.image_symm] at h

end BordismPresentation.Model
