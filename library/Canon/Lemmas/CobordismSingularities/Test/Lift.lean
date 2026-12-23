import Canon.Lemmas.CobordismSingularities.LengthZero
import Canon.Lemmas.CobordismSingularities.Test.Forget

/-!
# Bordisms with a point link are collared bordisms with free boundary

A tuple of framed bordisms with free boundary with exact collars and boundaries on the even
positions is the open stratum, labels forgotten, of a tuple of bordisms with singularities whose
link is the point: the open stratum is framed on the half of its symmetric double, and the stratum
of codimension one is its wall.  So forgetting the stratum of codimension one is a bijection from
the bordisms with singularities onto these bordisms with free boundary.

## Main results

* `CobordismSingularities.Test.isStratum_unlabel_preimage`: the open stratum.
* `CobordismSingularities.Test.isStratum_wallStratum`: the stratum of codimension one.
* `CobordismSingularities.Test.isTuple_ofFree`: the singular bordism.
* `CobordismSingularities.Test.range_forgetTuple`: the image of forgetting.
-/

open Bundle HigherBord
open CobordismProgram.Fold (FrGraph)

namespace CobordismSingularities.Test

noncomputable section

variable {n m l : ℕ} {K : Fin (n + 1) → ℕ}

/-- The graphs of a tuple with free boundary with exact collars, given one label, are a stratum
with one corner. -/
theorem isStratum_unlabel_preimage {L : Type} [Unique L] (p : StableFrBdryTuple n (n + 1) m K l)
    (hc : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) :
    IsStratum (n := n + 1) (j := 0) 1 p.1.1.1 fun β =>
      (unlabel ⁻¹' p.1.1.2 β : Set (StratumGraph (n + 1) 0 L l)) := by
  obtain ⟨q, hI, -, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  choose σ₀ hσI hσG using hσ
  choose σ hσI' hσG' using fun β => StrSimplex.exists_graphInf_eq (Nat.le_succ r) (σ₀ β)
  have hI₀ : ∀ β, (σ β).I = p.1.1.1 := fun β => (hσI' β).trans ((hσI β).trans hI)
  have hGσ : ∀ β, (σ β).graphInf = q.1.2 β := fun β => (hσG' β).trans (hσG β)
  have hM : Pairwise (Function.onFun Disjoint fun β => (σ β).M) := fun β β' hne => by
    have h := hdisj hne
    simp only [Function.onFun, GraphInf.support, ← hGσ, StrSimplex.image_graphInf,
      Set.disjoint_image_iff Total.toInf_injective] at h
    exact h
  have hhalf : ∀ β, halfGraph (halfFraming (σ β)) = p.1.1.2 β := fun β => by
    rw [(halfGraph_halfFraming (σ β)).2.2, hGσ, hG]
  choose δ F hδI hδM hδsym hF hFlin hFG using fun β => exists_double
    (halfGraph_halfFraming (σ β)).2.1 (halfGraph_halfFraming (σ β)).1
    (show IsCollared (σ β).toPBordSimplex.I (halfGraph (halfFraming (σ β))) by
      rw [hhalf, hI₀]; exact hc β)
  refine ⟨r + 1, δ, fun β β' hne => ?_, fun β => ⟨(hδI β).trans (hI₀ β), fun x hx i hi => ?_, ?_⟩⟩
  · show Disjoint (δ β).M (δ β').M
    rw [hδM, hδM]
    exact (hM hne).preimage _
  · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    exact hδsym β x hx
  · let φ : cornerBundle (δ β).M 1 → halfBundle (δ β).M := fun w =>
      ⟨w.1, w.2.1, w.2.2 0 Nat.one_pos⟩
    let c : EuclideanSpace ℝ (Fin (n + 1)) →
        TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n + 1)))) := fun v =>
      TotalSpace.mk' _ (WithTopology.toTopology ⊥ default) v
    have hc' : Continuous c := (Bundle.Trivial.isInducing_toProd _ _).continuous_iff.2
      (continuous_const.prodMk continuous_id)
    refine ⟨c ∘ F β ∘ φ,
      hc'.comp ((hF β).comp (Continuous.subtype_mk continuous_subtype_val _)),
      fun x hx hpos => ?_, ?_⟩
    · obtain ⟨e, he⟩ := hFlin β x hx (hpos 0 Nat.one_pos)
      exact ⟨WithTopology.toTopology ⊥ default, e, fun w hw => congrArg c (he (φ w) hw)⟩
    · show unlabel ⁻¹' p.1.1.2 β = _
      rw [← hhalf β, ← hFG β]
      ext z
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨⟨w.1, w.2.1, fun i hi => ?_⟩, ?_⟩
        · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
          exact w.2.2
        · refine Prod.ext (congrArg Prod.fst hw :) (TotalSpace.ext ?_ (heq_of_eq ?_))
          · exact congrArg (WithTopology.toTopology ⊥) (Subsingleton.elim (α := L) _ _)
          · exact congrArg (fun y : FrGraph n (n + 1) l => y.2.snd) hw
      · rintro ⟨w, rfl⟩
        exact ⟨φ w, rfl⟩

/-- The walls of a tuple with free boundary, labelled in a one-point set, are a stratum of
codimension one without corners. -/
theorem isStratum_wallStratum (L : Type) [Unique L] (p : StableFrBdryTuple n (n + 1) m K l) :
    IsStratum (n := n + 1) (j := 1) 0 p.1.1.1 fun β => wallStratum L (p.1.1.2 β) := by
  obtain ⟨q, hI, hG⟩ := exists_stableStrTuple_labelledWall (WithDiscreteTopology L) p
  have h : IsStratum (n := n + 1) (j := 1) (L := L) 0 q.1.1 q.1.2 := (isStratum_zero_iff _ _).2 q.2
  rwa [hI, show q.1.2 = _ from funext hG] at h

/-- A graph given labels, with the labels forgotten again. -/
theorem image_unlabel_preimage {L : Type} [Unique L] (H : Set (FrGraph n (n + 1) l)) :
    unlabel '' (unlabel ⁻¹' H : Set (StratumGraph (n + 1) 0 L l)) = H :=
  Set.image_preimage_eq H fun z =>
    ⟨(z.1, TotalSpace.mk' _ (WithTopology.toTopology ⊥ default) z.2.snd), rfl⟩

variable {X : SingularityShape (n + 1) 1}

/-- The strata of the singular bordism under a tuple with free boundary: the graphs with the one
label, and their walls. -/
def freeStrata (X : SingularityShape (n + 1) 1) (H : Fin m → Set (FrGraph n (n + 1) l)) :
    ∀ j : Fin 2, Fin m → Set (X.Graph j l)
  | 0, β => unlabel ⁻¹' H β
  | 1, β => wallStratum (X.Label 1) (H β)

variable (hX : IsPointLink X) [Unique (X.Label 0)] [Unique (X.Label (0 : Fin 1).succ)]

include hX in
/-- **Lifting.** A tuple with free boundary with exact collars and boundaries on the even
positions gives a tuple of bordisms with the point as link. -/
theorem isTuple_ofFree (p : StableFrBdryTuple n (n + 1) m K l)
    (hc : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) (hs : ∀ β, IsWallSupported (p.1.1.2 β)) :
    X.IsTuple p.1.1.1 (freeStrata X p.1.1.2) := by
  have hin : ∀ β, GraphInf.IsInwardFramed (p.1.1.2 β) := p.2
  have hbox : ∀ β, ∀ z ∈ p.1.1.2 β, z.1.1.2 ∈ boxFamily p.1.1.1 := fun β => p.1.subset_box β
  refine ⟨fun j => ?_, ⟨fun j β z hz i hi => ?_, fun i j β => ?_⟩, hX.isLink,
    Nat.le_add_left 1 n⟩
  · match j with
    | 0 => exact isStratum_unlabel_preimage p hc
    | 1 => exact isStratum_wallStratum (X.Label (0 : Fin 1).succ) p
  · match j with
    | 0 =>
      exfalso
      apply hi
      rcases Nat.eq_zero_or_pos i with h | h
      · exact Or.inl (show i < 1 by omega)
      · exact Or.inr ⟨h, by simp⟩
    | 1 => exact wallStratum_supported (hin β) (hs β) hz i hi
  · match i, j with
    | 0, 0 => exact cone_wallStratum hX (hbox β) (hin β) (hc β)

/-- A tuple with free boundary with exact collars and boundaries on the even positions is
forgotten from its lift. -/
theorem forgetTuple_ofFree (p : StableFrBdryTuple n (n + 1) m K l)
    (hc : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) (hs : ∀ β, IsWallSupported (p.1.1.2 β)) :
    forgetTuple hX (⟨(p.1.1.1, freeStrata X p.1.1.2), isTuple_ofFree hX p hc hs⟩ :
      X.Tuple m K l) = p :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => image_unlabel_preimage (p.1.1.2 β))))

/-- **Bordisms with the point as link are manifolds with boundary.** Forgetting the stratum of
codimension one maps them, injectively by `forgetTuple_injective`, onto the framed bordisms with
free boundary that have an exact collar and their boundary on the even positions. -/
theorem range_forgetTuple :
    Set.range (forgetTuple hX (m := m) (K := K) (l := l)) =
      {p | ∀ β, IsCollared p.1.1.1 (p.1.1.2 β) ∧ IsWallSupported (p.1.1.2 β)} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩ β
    exact ⟨isCollared_forgetTuple hX q β, isWallSupported_forgetTuple hX q β⟩
  · exact fun h => ⟨_, forgetTuple_ofFree hX p (fun β => (h β).1) fun β => (h β).2⟩

end

end CobordismSingularities.Test
