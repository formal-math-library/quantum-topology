/-
Horizontal gluings of representatives of equal classes have equal classes.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Collared
import Canon.Lemmas.BordismPresentation.Signature.StackedEq

/-!
# Horizontal composition does not depend on the representatives

A horizontal gluing of representatives of 2-morphisms is collared when the 1-morphisms it runs
between are collared gluings.  Two horizontal gluings of related pairs of representatives over
the same gluings of 1-morphisms have diffeomorphic bordisms; where the signature of a glued part
depends only on the boundary data and on the signatures of the two pieces
(`BordismPresentation.Signature.HorizontalLocality`) they are related, and where signatures
determine the classes their classes are equal.

## Main definitions

* `BordismPresentation.Signature.IsCollaredHGluing`.
* `BordismPresentation.Signature.HorizontalLocality A B C`.

## Main results

* `BordismPresentation.Signature.exists_diffeomorph_of_isHorizontalGluing`.
* `BordismPresentation.Signature.mk_eq_mk_of_isCollaredHGluing`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B C : Obj}

/-- The representative `z`, from `h` to `h'`, is a horizontal gluing of `x` and `y` by the given
maps of bordisms and of bounding 4-manifolds, where `h` and `h'` are collared gluings by the
given maps (`BordismB.CSig.Hom.IsCollaredGluing`). -/
structure IsCollaredHGluing {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
    (a₁ : f.bordism.carrier → h.bordism.carrier) (a₂ : g.bordism.carrier → h.bordism.carrier)
    (b₁ : f'.bordism.carrier → h'.bordism.carrier) (b₂ : g'.bordism.carrier → h'.bordism.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
    (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier)
    (x : TwoHom f f') (y : TwoHom g g') (z : TwoHom h h')
    (j : x.bordism.carrier → z.bordism.carrier) (j' : y.bordism.carrier → z.bordism.carrier)
    (i : x.bounding.carrier → z.bounding.carrier)
    (i' : y.bounding.carrier → z.bounding.carrier) : Prop where
  /-- The source is a collared gluing. -/
  source : f.IsCollaredGluing g h a₁ a₂ k₁ k₂
  /-- The target is a collared gluing. -/
  target : f'.IsCollaredGluing g' h' b₁ b₂ l₁ l₂
  /-- The bordism is a horizontal gluing. -/
  bordism : TwoBordism.IsHorizontalGluing x.bordism y.bordism z.bordism a₁ a₂ b₁ b₂ j j'
  /-- The bounding 4-manifolds are glued along the middle cylinder. -/
  bounding : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.collarOut y.collarIn x.bounding.orientation
    y.bounding.orientation z.bounding.orientation i i'
  source_left : ∀ p, z.boundaryIncl (z.inclSource (k₁ p)) = i (x.boundaryIncl (x.inclSource p))
  source_right : ∀ p, z.boundaryIncl (z.inclSource (k₂ p)) = i' (y.boundaryIncl (y.inclSource p))
  target_left : ∀ p, z.boundaryIncl (z.inclTarget (l₁ p)) = i (x.boundaryIncl (x.inclTarget p))
  target_right : ∀ p, z.boundaryIncl (z.inclTarget (l₂ p)) = i' (y.boundaryIncl (y.inclTarget p))
  bordism_left : ∀ p, z.boundaryIncl (z.inclBordism (j p)) = i (x.boundaryIncl (x.inclBordism p))
  bordism_right : ∀ p,
    z.boundaryIncl (z.inclBordism (j' p)) = i' (y.boundaryIncl (y.inclBordism p))
  side_in : ∀ p, z.boundaryIncl (z.inclIn p) = i (x.boundaryIncl (x.inclIn p))
  side_out : ∀ p, z.boundaryIncl (z.inclOut p) = i' (y.boundaryIncl (y.inclOut p))

variable {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier}
  {l₂ : g'.bounding.carrier → h'.bounding.carrier}

/-- A collared horizontal gluing is a horizontal gluing. -/
theorem IsCollaredHGluing.isHorizontalGluing {x : TwoHom f f'} {y : TwoHom g g'}
    {z : TwoHom h h'} {j : x.bordism.carrier → z.bordism.carrier}
    {j' : y.bordism.carrier → z.bordism.carrier} {i : x.bounding.carrier → z.bounding.carrier}
    {i' : y.bounding.carrier → z.bounding.carrier}
    (hz : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i') :
    x.IsHorizontalGluing y z a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ :=
  ⟨j, j', i, i', hz.bordism, hz.bounding, hz.source_left, hz.source_right, hz.target_left,
    hz.target_right, hz.bordism_left, hz.bordism_right, hz.side_in, hz.side_out⟩

/-- Two horizontal gluings of diffeomorphic pieces over the same gluings of their ends are
diffeomorphic by a map which matches the pieces and respects the four collars. -/
theorem exists_diffeomorph_of_isHorizontalGluing {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {U V : BordismB M P} {W W₁ : TwoBordism S T}
    {W' W₁' : TwoBordism S' T'} {X X₁ : TwoBordism U V} {c₁ : S.carrier → U.carrier}
    {c₂ : S'.carrier → U.carrier} {d₁ : T.carrier → V.carrier} {d₂ : T'.carrier → V.carrier}
    {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier} {s : W₁.carrier → X₁.carrier}
    {s' : W₁'.carrier → X₁.carrier}
    (hX : TwoBordism.IsHorizontalGluing W W' X c₁ c₂ d₁ d₂ j j')
    (hX₁ : TwoBordism.IsHorizontalGluing W₁ W₁' X₁ c₁ c₂ d₁ d₂ s s')
    (φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W₁.carrier)
    (φ' : W'.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W₁'.carrier)
    (hφ : W.orientation.Preserves W₁.orientation φ)
    (hφ' : W'.orientation.Preserves W₁'.orientation φ') {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      φ (W.sourceCollar p) = W₁.sourceCollar p)
    (ht : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      φ (W.targetCollar p) = W₁.targetCollar p)
    (hs' : ∀ p : EuclideanHalfSpace 1 × S'.carrier, p.1.1 0 < ε →
      φ' (W'.sourceCollar p) = W₁'.sourceCollar p)
    (ht' : ∀ p : EuclideanHalfSpace 1 × T'.carrier, p.1.1 0 < ε →
      φ' (W'.targetCollar p) = W₁'.targetCollar p)
    (hin : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      φ (W.inCollar p) = W₁.inCollar p)
    (hmid : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
      φ (W.outCollar p) = W₁.outCollar p)
    (hmid' : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
      φ' (W'.inCollar p) = W₁'.inCollar p)
    (hout : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder P).carrier, p.1.1 0 < ε →
      φ' (W'.outCollar p) = W₁'.outCollar p) :
    ∃ Φ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X₁.carrier,
      X.orientation.Preserves X₁.orientation Φ ∧ (∀ p, Φ (j p) = s (φ p)) ∧
        (∀ p, Φ (j' p) = s' (φ' p)) ∧
        ∃ δ : ℝ, 0 < δ ∧
          (∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < δ →
            Φ (X.sourceCollar p) = X₁.sourceCollar p) ∧
          (∀ p : EuclideanHalfSpace 1 × V.carrier, p.1.1 0 < δ →
            Φ (X.targetCollar p) = X₁.targetCollar p) ∧
          (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < δ →
            Φ (X.inCollar p) = X₁.inCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder P).carrier, p.1.1 0 < δ →
            Φ (X.outCollar p) = X₁.outCollar p := by
  obtain ⟨hU, hV, hX', ⟨e₁, he₁, gin⟩, ⟨e₂, he₂, gout⟩, ⟨e₃, he₃, gsrc⟩, ⟨e₄, he₄, gtgt⟩⟩ := hX
  obtain ⟨-, -, hX₁', ⟨e₅, he₅, gin'⟩, ⟨e₆, he₆, gout'⟩, ⟨e₇, he₇, gsrc'⟩, ⟨e₈, he₈, gtgt'⟩⟩ :=
    hX₁
  obtain ⟨Φ, hΦ, h₁, h₂⟩ := IsSeamGluing.exists_diffeomorph hX'
    (IsSeamGluing.comp_of_collar_eq hX₁' φ φ' hφ hφ' hε hmid hmid') W.injective_outCollar
  obtain ⟨δ, hδ, d₀, d₁', d₂', d₃, d₄, d₅, d₆, d₇, d₈⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ e₁ ∧
      δ ≤ e₂ ∧ δ ≤ e₃ ∧ δ ≤ e₄ ∧ δ ≤ e₅ ∧ δ ≤ e₆ ∧ δ ≤ e₇ ∧ δ ≤ e₈ := by
    refine ⟨min ε (min (min (min e₁ e₂) (min e₃ e₄)) (min (min e₅ e₆) (min e₇ e₈))), ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨hε, ⟨⟨he₁, he₂⟩, he₃, he₄⟩, ⟨he₅, he₆⟩, he₇, he₈⟩
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨Φ, hΦ, h₁, h₂, δ, hδ, ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rintro ⟨t, q⟩ hp
    rcases hU.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact (congrArg Φ ((gsrc t (hp.trans_le d₃)).1 w).symm).trans ((h₁ _).trans
        ((congrArg s (hs (t, w) (hp.trans_le d₀))).trans ((gsrc' t (hp.trans_le d₇)).1 w)))
    · exact (congrArg Φ ((gsrc t (hp.trans_le d₃)).2 w).symm).trans ((h₂ _).trans
        ((congrArg s' (hs' (t, w) (hp.trans_le d₀))).trans ((gsrc' t (hp.trans_le d₇)).2 w)))
  · rintro ⟨t, q⟩ hp
    rcases hV.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact (congrArg Φ ((gtgt t (hp.trans_le d₄)).1 w).symm).trans ((h₁ _).trans
        ((congrArg s (ht (t, w) (hp.trans_le d₀))).trans ((gtgt' t (hp.trans_le d₈)).1 w)))
    · exact (congrArg Φ ((gtgt t (hp.trans_le d₄)).2 w).symm).trans ((h₂ _).trans
        ((congrArg s' (ht' (t, w) (hp.trans_le d₀))).trans ((gtgt' t (hp.trans_le d₈)).2 w)))
  · exact (congrArg Φ (gin p (hp.trans_le d₁')).symm).trans ((h₁ _).trans
      ((congrArg s (hin p (hp.trans_le d₀))).trans (gin' p (hp.trans_le d₅))))
  · exact (congrArg Φ (gout p (hp.trans_le d₂')).symm).trans ((h₂ _).trans
      ((congrArg s' (hout p (hp.trans_le d₀))).trans (gout' p (hp.trans_le d₆))))

/-- Locality of the signature in collared horizontal gluings: if two gluings over the same
gluings of 1-morphisms have the same boundary data, parts of them which correspond have equal
signatures as soon as what they cut out of the two pieces has. -/
def HorizontalLocality (A B C : Obj) : Prop :=
  ∀ {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {x x₁ : TwoHom f f'} {y y₁ : TwoHom g g'} {z z₁ : TwoHom h h'}
    {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
    {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier}
    {s : x₁.bordism.carrier → z₁.bordism.carrier} {s' : y₁.bordism.carrier → z₁.bordism.carrier}
    {t : x₁.bounding.carrier → z₁.bounding.carrier}
    {t' : y₁.bounding.carrier → z₁.bounding.carrier}
    {ψx : x.bordism.carrier → x₁.bordism.carrier} {ψy : y.bordism.carrier → y₁.bordism.carrier}
    {ψ : z.bordism.carrier → z₁.bordism.carrier}
    {φx : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x₁.closed.carrier}
    {φy : y.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y₁.closed.carrier}
    {φ : z.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      z₁.closed.carrier},
    IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i' →
    IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x₁ y₁ z₁ s s' t t' →
    ExtendsMap x x₁ ψx φx → ExtendsMap y y₁ ψy φy → ExtendsMap z z₁ ψ φ →
    (∀ p, ψ (j p) = s (ψx p)) → (∀ p, ψ (j' p) = s' (ψy p)) →
    ∀ (D : Opens z.bounding.carrier) (D' : Opens z₁.bounding.carrier),
      IsClosed (D : Set z.bounding.carrier) → IsClosed (D' : Set z₁.bounding.carrier) →
      (∀ p, z.boundaryIncl p ∈ D ↔ z₁.boundaryIncl (φ p) ∈ D') →
      ∀ (Dx : Opens x.bounding.carrier) (Dx' : Opens x₁.bounding.carrier)
        (Dy : Opens y.bounding.carrier) (Dy' : Opens y₁.bounding.carrier),
        (∀ w, w ∈ Dx ↔ i w ∈ D) → (∀ w, w ∈ Dx' ↔ t w ∈ D') →
        (∀ w, w ∈ Dy ↔ i' w ∈ D) → (∀ w, w ∈ Dy' ↔ t' w ∈ D') →
        (∀ n, Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens Dx) n ↔
          Manifold.IsSignature 1 (x₁.bounding.orientation.restrictOpens Dx') n) →
        (∀ n, Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens Dy) n ↔
          Manifold.IsSignature 1 (y₁.bounding.orientation.restrictOpens Dy') n) →
        ∀ n, Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens D) n ↔
          Manifold.IsSignature 1 (z₁.bounding.orientation.restrictOpens D') n

variable {x x₁ : TwoHom f f'} {y y₁ : TwoHom g g'} {z z₁ : TwoHom h h'}
  {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
  {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier}
  {s : x₁.bordism.carrier → z₁.bordism.carrier} {s' : y₁.bordism.carrier → z₁.bordism.carrier}
  {t : x₁.bounding.carrier → z₁.bounding.carrier}
  {t' : y₁.bounding.carrier → z₁.bounding.carrier}

/-- Collared horizontal gluings of related representatives are related. -/
theorem IsRelated.of_isCollaredHGluing (hloc : HorizontalLocality A B C) (hx : IsRelated x x₁)
    (hy : IsRelated y y₁) (hz : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i')
    (hz₁ : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x₁ y₁ z₁ s s' t t') : IsRelated z z₁ := by
  obtain ⟨ψx, ⟨hψx, εx, hεx, xs, xt, xin, xout⟩, xsig⟩ := hx
  obtain ⟨ψy, ⟨hψy, εy, hεy, ys, yt, yin, yout⟩, ysig⟩ := hy
  have he : ∀ {r : ℝ}, r < min εx εy → r < εx ∧ r < εy := fun hr => lt_min_iff.1 hr
  obtain ⟨ψ, hψ, hj, hj', δ, hδ, zs, zt, zin, zout⟩ := exists_diffeomorph_of_isHorizontalGluing
    hz.bordism hz₁.bordism ψx ψy hψx hψy (lt_min hεx hεy)
    (fun p hp => xs p (he hp).1) (fun p hp => xt p (he hp).1) (fun p hp => ys p (he hp).2)
    (fun p hp => yt p (he hp).2) (fun p hp => xin p (he hp).1) (fun p hp => xout p (he hp).1)
    (fun p hp => yin p (he hp).2) (fun p hp => yout p (he hp).2)
  obtain ⟨φ, hφ⟩ := z.isClosedUp.exists_diffeomorph z₁.isClosedUp ψ hψ hδ zs zt zin zout
  obtain ⟨φx, hφx⟩ := x.isClosedUp.exists_diffeomorph x₁.isClosedUp ψx hψx hεx xs xt xin xout
  obtain ⟨φy, hφy⟩ := y.isClosedUp.exists_diffeomorph y₁.isClosedUp ψy hψy hεy ys yt yin yout
  refine ⟨ψ, ⟨hψ, δ, hδ, zs, zt, zin, zout⟩, fun D D' hD hD' hDD' n => ?_⟩
  have hbd : ∀ p, z.boundaryIncl p ∈ D ↔ z₁.boundaryIncl (φ p) ∈ D' := by
    obtain ⟨E, hE, hDE⟩ := exists_part_of_closed_map φ.toHomeomorph D hD
    obtain rfl : E = D' := eq_of_inclBordism_mem_iff z₁ hE hD' fun q => by
      obtain ⟨p, rfl⟩ := ψ.surjective q
      refine Iff.trans ?_ (hDD' p)
      rw [hDE (z.inclBordism p)]
      exact iff_of_eq (congrArg (fun r => z₁.boundaryIncl r ∈ E) (hφ.2.1 p).symm)
    exact hDE
  obtain ⟨hi, hi'⟩ := hz.bounding.1
  obtain ⟨ht, ht'⟩ := hz₁.bounding.1
  let Dx : Opens x.bounding.carrier := ⟨i ⁻¹' D, D.2.preimage hi⟩
  let Dx' : Opens x₁.bounding.carrier := ⟨t ⁻¹' D', D'.2.preimage ht⟩
  let Dy : Opens y.bounding.carrier := ⟨i' ⁻¹' D, D.2.preimage hi'⟩
  let Dy' : Opens y₁.bounding.carrier := ⟨t' ⁻¹' D', D'.2.preimage ht'⟩
  refine hloc hz hz₁ (ψx := ψx) (ψy := ψy) (ψ := ψ) (φx := φx) (φy := φy) (φ := φ) hφx hφy hφ
    hj hj' D D' hD hD' hbd Dx Dx' Dy Dy' (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (xsig Dx Dx' (hD.preimage hi) (hD'.preimage ht) fun p => ?_)
    (ysig Dy Dy' (hD.preimage hi') (hD'.preimage ht') fun p => ?_) n
  · show i _ ∈ D ↔ t _ ∈ D'
    rw [← hz.bordism_left p, ← hz₁.bordism_left (ψx p), ← hj p]
    exact hDD' _
  · show i' _ ∈ D ↔ t' _ ∈ D'
    rw [← hz.bordism_right p, ← hz₁.bordism_right (ψy p), ← hj' p]
    exact hDD' _

/-- Collared horizontal gluings of representatives of equal classes are of one class. -/
theorem mk_eq_mk_of_isCollaredHGluing (hdet : WeightsDetermine A C)
    (hloc : HorizontalLocality A B C) (hx : TwoClass.mk x = TwoClass.mk x₁)
    (hy : TwoClass.mk y = TwoClass.mk y₁)
    (hz : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i')
    (hz₁ : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x₁ y₁ z₁ s s' t t') :
    TwoClass.mk z = TwoClass.mk z₁ :=
  (IsRelated.of_isCollaredHGluing hloc (isRelated_of_mk_eq_mk hx) (isRelated_of_mk_eq_mk hy)
    hz hz₁).mk_eq_mk hdet

end BordismPresentation.Signature

end
