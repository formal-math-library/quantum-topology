/-
A closed manifold made of four quarters around a piece with a crease, and its signature.
-/
import Canon.Lemmas.BordismPresentation.Signature.Locality.Crease
import Canon.Lemmas.BordismPresentation.Signature.Locality.Slit

/-!
# Four quarters around a piece

A closed oriented 4-manifold `V` may be made of bounding manifolds `W`, `-W'`, `Y`, `-Y'` of
which the first two meet along the common boundary outside a closed set `S`, the last two along
the common boundary outside a closed set `T`, and each of the first two meets the last two along
`S` and `T` only.  If neighbourhoods of the pieces can be moved as asked by
`exists_homotopy_off_piece`, its signature is `(s W - s W') + (s Y - s Y')`: the correction of
Wall does not appear.

## Main definitions

* `BordismPresentation.SignatureLayer.IsFourQuarters`: `V` is made of the four quarters.

## Main results

* `BordismPresentation.SignatureLayer.IsFourQuarters.signatureIn_univ_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module AlgebraicTopology BordismB

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {P' : Type} [TopologicalSpace P'] [ChartedSpace H P']
  [IsManifold I ∞ P'] {o' : Manifold.Orientation I P'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {p : Manifold.Orientation I Q} {Q' : Type} [TopologicalSpace Q'] [ChartedSpace H Q']
  [IsManifold I ∞ Q'] {p' : Manifold.Orientation I Q'}
  {V : Type} [TopologicalSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V] [IsManifold ((𝓡∂ 1).prod I) ∞ V]

/-- The map `a` carries the interior of `W` into `V` openly, keeping the orientations. -/
def IsOrientedOnCore (W : Bounding I P o)
    (oW : Manifold.Orientation ((𝓡∂ 1).prod I) W.carrier)
    (oV : Manifold.Orientation ((𝓡∂ 1).prod I) V) (a : C(W.carrier, V)) : Prop :=
  ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ a w ∧
    oW.PreservesAt oV a w

/-- The manifold `V` is made of the four quarters `W`, `-W'`, `Y`, `-Y'`: the first two agree
exactly over the closure of the complement of `S`, the last two over that of `T`, and each of
the first two meets each of the last two over `S` and `T` only, the piece of each quarter lying
in one of the other pair. -/
structure IsFourQuarters (W : Bounding I P o) (W' : Bounding I P' o') (Y : Bounding I Q p)
    (Y' : Bounding I Q' p') (φ : P ≃ₘ^∞⟮I, I⟯ P') (ψ : Q ≃ₘ^∞⟮I, I⟯ Q') (S : Set P) (T : Set Q)
    (oV : Manifold.Orientation ((𝓡∂ 1).prod I) V) (a : C(W.carrier, V)) (a' : C(W'.carrier, V))
    (b : C(Y.carrier, V)) (b' : C(Y'.carrier, V)) : Prop where
  isClosed_left : IsClosed S
  isClosed_right : IsClosed T
  preserves_left : o.Preserves o' φ
  preserves_right : p.Preserves p' ψ
  injective : (Injective a ∧ Injective a') ∧ Injective b ∧ Injective b'
  cover : ∀ v, (v ∈ range a ∨ v ∈ range a') ∨ v ∈ range b ∨ v ∈ range b'
  outer_left : ∀ w w', a w = a' w' → ∃ x ∈ closure Sᶜ,
    w = W.collar (Manifold.halfLineMk 0, x) ∧ w' = W'.collar (Manifold.halfLineMk 0, φ x)
  outer_left_eq : ∀ x ∈ closure Sᶜ,
    a (W.collar (Manifold.halfLineMk 0, x)) = a' (W'.collar (Manifold.halfLineMk 0, φ x))
  outer_right : ∀ y y', b y = b' y' → ∃ q,
    y = Y.collar (Manifold.halfLineMk 0, q) ∧ y' = Y'.collar (Manifold.halfLineMk 0, ψ q)
  outer_right_eq : ∀ q ∈ closure Tᶜ,
    b (Y.collar (Manifold.halfLineMk 0, q)) = b' (Y'.collar (Manifold.halfLineMk 0, ψ q))
  inner : ∀ w y, a w = b y → ∃ x ∈ S, ∃ q ∈ T,
    w = W.collar (Manifold.halfLineMk 0, x) ∧ y = Y.collar (Manifold.halfLineMk 0, q)
  inner_right : ∀ w y, a w = b' y → ∃ x ∈ S, ∃ q ∈ T,
    w = W.collar (Manifold.halfLineMk 0, x) ∧ y = Y'.collar (Manifold.halfLineMk 0, ψ q)
  inner_left : ∀ w y, a' w = b y → ∃ x ∈ S, ∃ q ∈ T,
    w = W'.collar (Manifold.halfLineMk 0, φ x) ∧ y = Y.collar (Manifold.halfLineMk 0, q)
  inner' : ∀ w y, a' w = b' y → ∃ x ∈ S, ∃ q ∈ T,
    w = W'.collar (Manifold.halfLineMk 0, φ x) ∧ y = Y'.collar (Manifold.halfLineMk 0, ψ q)
  piece_left : ∀ x ∈ S, a (W.collar (Manifold.halfLineMk 0, x)) ∈ range b ∧
    a' (W'.collar (Manifold.halfLineMk 0, φ x)) ∈ range b'
  piece_right : ∀ q ∈ T, b (Y.collar (Manifold.halfLineMk 0, q)) ∈ range a ∧
    b' (Y'.collar (Manifold.halfLineMk 0, ψ q)) ∈ range a'
  oriented : (IsOrientedOnCore W W.orientation oV a ∧
      IsOrientedOnCore W' (-W'.orientation) oV a') ∧
    IsOrientedOnCore Y Y.orientation oV b ∧ IsOrientedOnCore Y' (-Y'.orientation) oV b'

namespace IsFourQuarters

variable {W : Bounding I P o} {W' : Bounding I P' o'} {Y : Bounding I Q p}
  {Y' : Bounding I Q' p'} {φ : P ≃ₘ^∞⟮I, I⟯ P'} {ψ : Q ≃ₘ^∞⟮I, I⟯ Q'} {S : Set P} {T : Set Q}
  {oV : Manifold.Orientation ((𝓡∂ 1).prod I) V} {a : C(W.carrier, V)} {a' : C(W'.carrier, V)}
  {b : C(Y.carrier, V)} {b' : C(Y'.carrier, V)}

variable (h : IsFourQuarters W W' Y Y' φ ψ S T oV a a' b b') [T2Space V] [CompactSpace V]
  (hO : IsOrientation fun (z : singularChain V 4) x => Manifold.IsLocalCycleAt oV z x)
include h

/-- The signature of the first pair of quarters, off the second pair. -/
theorem signatureIn_left (hE : finrank ℝ E = 3)
    (hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v) {sW sW' : ℤ}
    (hsW : Manifold.IsSignature 1 W.orientation sW)
    (hsW' : Manifold.IsSignature 1 W'.orientation sW') :
    signatureIn hO (k := 1 + 1) rfl (range b ∪ range b')ᶜ = sW - sW' := by
  refine signatureIn_eq_sub_of_slit hE hO hV φ h.preserves_left h.isClosed_left
    (a := a) (a' := a') ?_ (fun v hv => (h.cover v).resolve_right hv) (fun w => ?_) (fun w => ?_)
    h.injective.1.1 h.injective.1.2 (fun w w' hw => ?_) h.oriented.1.1 h.oriented.1.2 hsW hsW'
  · exact ((isCompact_range b.continuous).union
      (isCompact_range b'.continuous)).isClosed.isOpen_compl
  · refine ⟨fun hw x hx he => hw (he ▸ Or.inl (h.piece_left x hx).1), fun hw hm => ?_⟩
    rcases hm with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨x, hx, -, -, he, -⟩ := h.inner w y hy.symm
      exact hw x hx he
    · obtain ⟨x, hx, -, -, he, -⟩ := h.inner_right w y hy.symm
      exact hw x hx he
  · refine ⟨fun hw x hx he => hw (he ▸ Or.inr (h.piece_left x hx).2), fun hw hm => ?_⟩
    rcases hm with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨x, hx, -, -, he, -⟩ := h.inner_left w y hy.symm
      exact hw x hx he
    · obtain ⟨x, hx, -, -, he, -⟩ := h.inner' w y hy.symm
      exact hw x hx he
  · constructor
    · intro he
      obtain ⟨x, -, e₁, e₂⟩ := h.outer_left w w' he
      exact ⟨x, e₁, e₂⟩
    · rintro ⟨x, rfl, rfl⟩
      exact h.outer_left_eq x (subset_closure fun hx => hw (Or.inl (h.piece_left x hx).1))

/-- The signature of the second pair of quarters, off the first pair. -/
theorem signatureIn_right (hE : finrank ℝ E = 3)
    (hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v) {sY sY' : ℤ}
    (hsY : Manifold.IsSignature 1 Y.orientation sY)
    (hsY' : Manifold.IsSignature 1 Y'.orientation sY') :
    signatureIn hO (k := 1 + 1) rfl (range a ∪ range a')ᶜ = sY - sY' := by
  refine signatureIn_eq_sub_of_slit hE hO hV ψ h.preserves_right h.isClosed_right
    (a := b) (a' := b') ?_ (fun v hv => (h.cover v).resolve_left hv) (fun w => ?_) (fun w => ?_)
    h.injective.2.1 h.injective.2.2 (fun w w' hw => ?_) h.oriented.2.1 h.oriented.2.2 hsY hsY'
  · exact ((isCompact_range a.continuous).union
      (isCompact_range a'.continuous)).isClosed.isOpen_compl
  · refine ⟨fun hw x hx he => hw (he ▸ Or.inl (h.piece_right x hx).1), fun hw hm => ?_⟩
    rcases hm with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨-, -, q, hq, -, he⟩ := h.inner y w hy
      exact hw q hq he
    · obtain ⟨-, -, q, hq, -, he⟩ := h.inner_left y w hy
      exact hw q hq he
  · refine ⟨fun hw x hx he => hw (he ▸ Or.inr (h.piece_right x hx).2), fun hw hm => ?_⟩
    rcases hm with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨-, -, q, hq, -, he⟩ := h.inner_right y w hy
      exact hw q hq he
    · obtain ⟨-, -, q, hq, -, he⟩ := h.inner' y w hy
      exact hw q hq he
  · constructor
    · intro he
      obtain ⟨x, e₁, e₂⟩ := h.outer_right w w' he
      exact ⟨x, e₁, e₂⟩
    · rintro ⟨x, rfl, rfl⟩
      exact h.outer_right_eq x (subset_closure fun hx => hw (Or.inl (h.piece_right x hx).1))

/-- **Locality for four quarters**: the signature is the sum of those of the two pairs. -/
theorem signatureIn_univ_eq (hE : finrank ℝ E = 3)
    (hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v) (Φ : C(unitInterval × P, P))
    (hΦ0 : ∀ x, Φ (0, x) = x) (hΦ : ∀ τ, ∀ x ∈ closure Sᶜ, Φ (τ, x) ∈ closure Sᶜ)
    (hΦ1 : ∀ x ∈ closure Sᶜ, Φ (1, x) ∉ S)
    {M : Set Q} (hM : IsOpen M) (hTM : T ⊆ M) (Ψ : C(unitInterval × M, Q))
    (hΨ0 : ∀ x : M, Ψ (0, x) = x) (hΨT : ∀ τ (x : M), (x : Q) ∈ T → Ψ (τ, x) = x)
    (hΨ : ∀ τ (x : M), (x : Q) ∈ closure Tᶜ → Ψ (τ, x) ∈ closure Tᶜ)
    (hΨ1 : ∀ x : M, Ψ (1, x) ∈ T) {sW sW' sY sY' : ℤ}
    (hsW : Manifold.IsSignature 1 W.orientation sW)
    (hsW' : Manifold.IsSignature 1 W'.orientation sW')
    (hsY : Manifold.IsSignature 1 Y.orientation sY)
    (hsY' : Manifold.IsSignature 1 Y'.orientation sY') :
    signatureIn hO (k := 1 + 1) rfl univ = (sW - sW') + (sY - sY') := by
  have := W.compactSpace_boundary
  have := Y.compactSpace_boundary
  have : T2Space P := (W.isOpenEmbedding_collar.isEmbedding.comp
    (isEmbedding_prodMkRight (X := EuclideanHalfSpace 1) (Manifold.halfLineMk 0))).t2Space
  have : T2Space Q := (Y.isOpenEmbedding_collar.isEmbedding.comp
    (isEmbedding_prodMkRight (X := EuclideanHalfSpace 1) (Manifold.halfLineMk 0))).t2Space
  -- the quarters, indexed by two values
  let Wq : Bool → Type := fun ε => cond ε W.carrier W'.carrier
  let Yq : Bool → Type := fun ε => cond ε Y.carrier Y'.carrier
  let tW : ∀ ε, TopologicalSpace (Wq ε) :=
    Bool.rec (inferInstance : TopologicalSpace W'.carrier)
      (inferInstance : TopologicalSpace W.carrier)
  let tY : ∀ ε, TopologicalSpace (Yq ε) :=
    Bool.rec (inferInstance : TopologicalSpace Y'.carrier)
      (inferInstance : TopologicalSpace Y.carrier)
  have cW : ∀ ε, CompactSpace (Wq ε) :=
    Bool.rec (inferInstance : CompactSpace W'.carrier)
      (inferInstance : CompactSpace W.carrier)
  have cY : ∀ ε, CompactSpace (Yq ε) :=
    Bool.rec (inferInstance : CompactSpace Y'.carrier)
      (inferInstance : CompactSpace Y.carrier)
  let aq : ∀ ε, C(Wq ε, V) := Bool.rec a' a
  let bq : ∀ ε, C(Yq ε, V) := Bool.rec b' b
  let cq : ∀ ε, EuclideanHalfSpace 1 × P → Wq ε :=
    Bool.rec (W'.collar ∘ Prod.map id φ) W.collar
  let dq : ∀ ε, EuclideanHalfSpace 1 × Q → Yq ε :=
    Bool.rec (Y'.collar ∘ Prod.map id ψ) Y.collar
  obtain ⟨N, hN, hSN, G, hG0, hG1⟩ := @exists_homotopy_off_piece V _ _ Wq Yq tW cW tY cY
    P Q _ _ _ _ _ _ S T aq bq cq dq h.isClosed_left h.isClosed_right
    (Bool.rec h.injective.1.2 h.injective.1.1) (Bool.rec h.injective.2.2 h.injective.2.1)
    (fun v => (h.cover v).imp
      (fun hv => hv.elim (fun ⟨w, e⟩ => ⟨true, w, e⟩) fun ⟨w, e⟩ => ⟨false, w, e⟩)
      fun hv => hv.elim (fun ⟨w, e⟩ => ⟨true, w, e⟩) fun ⟨w, e⟩ => ⟨false, w, e⟩)
    (Bool.rec (W'.isOpenEmbedding_collar.comp
      (Topology.IsOpenEmbedding.id.prodMap φ.toHomeomorph.isOpenEmbedding))
        W.isOpenEmbedding_collar)
    (Bool.rec (Y'.isOpenEmbedding_collar.comp
      (Topology.IsOpenEmbedding.id.prodMap ψ.toHomeomorph.isOpenEmbedding))
        Y.isOpenEmbedding_collar)
    (by
      rintro (_ | _) (_ | _) w w' hne he
      · exact absurd rfl hne
      · obtain ⟨x, hx, e₁, e₂⟩ := h.outer_left w' w he.symm
        exact ⟨x, hx, e₂, e₁⟩
      · exact h.outer_left w w' he
      · exact absurd rfl hne)
    (by
      rintro (_ | _) (_ | _) x hx
      · rfl
      · exact (h.outer_left_eq x hx).symm
      · exact h.outer_left_eq x hx
      · rfl)
    (by
      rintro (_ | _) (_ | _) w y he
      · exact h.inner' w y he
      · exact h.inner_left w y he
      · exact h.inner_right w y he
      · exact h.inner w y he)
    (by
      rintro (_ | _) q hq
      · obtain ⟨w, hw⟩ := (h.piece_right q hq).2
        exact ⟨false, w, hw⟩
      · obtain ⟨w, hw⟩ := (h.piece_right q hq).1
        exact ⟨true, w, hw⟩)
    (by
      rintro (_ | _) (_ | _) y y' hne he
      · exact absurd rfl hne
      · obtain ⟨q, e₁, e₂⟩ := h.outer_right y' y he.symm
        exact ⟨q, e₂, e₁⟩
      · obtain ⟨q, e₁, e₂⟩ := h.outer_right y y' he
        exact ⟨q, e₁, e₂⟩
      · exact absurd rfl hne)
    (by
      rintro (_ | _) (_ | _) q hq
      · rfl
      · exact (h.outer_right_eq q hq).symm
      · exact h.outer_right_eq q hq
      · rfl)
    Φ hΦ0 hΦ hΦ1 M hM hTM Ψ hΨ0 hΨT hΨ hΨ1
  have hU : IsOpen (range b ∪ range b')ᶜ := ((isCompact_range b.continuous).union
    (isCompact_range b'.continuous)).isClosed.isOpen_compl
  have hU' : IsOpen (range a ∪ range a')ᶜ := ((isCompact_range a.continuous).union
    (isCompact_range a'.continuous)).isClosed.isOpen_compl
  rw [signatureIn_univ_eq_add hO (by norm_num) rfl even_two hU hU' hN
    (eq_univ_of_forall fun v => ?_)
    (disjoint_left.2 fun v hv hv' => (h.cover v).elim hv' hv) G hG0 fun v => ?_,
    h.signatureIn_left hO hE hV hsW hsW', h.signatureIn_right hO hE hV hsY hsY']
  · by_cases hv : v ∈ range b ∪ range b'
    · by_cases hv' : v ∈ range a ∪ range a'
      · refine Or.inr ?_
        rcases hv' with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ S, w = W.collar (Manifold.halfLineMk 0, x) := by
            rcases hv with ⟨y, hy⟩ | ⟨y, hy⟩
            · obtain ⟨x, hx, -, -, e, -⟩ := h.inner w y hy.symm
              exact ⟨x, hx, e⟩
            · obtain ⟨x, hx, -, -, e, -⟩ := h.inner_right w y hy.symm
              exact ⟨x, hx, e⟩
          exact hSN true x hx
        · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ S, w = W'.collar (Manifold.halfLineMk 0, φ x) := by
            rcases hv with ⟨y, hy⟩ | ⟨y, hy⟩
            · obtain ⟨x, hx, -, -, e, -⟩ := h.inner_left w y hy.symm
              exact ⟨x, hx, e⟩
            · obtain ⟨x, hx, -, -, e, -⟩ := h.inner' w y hy.symm
              exact ⟨x, hx, e⟩
          exact hSN false x hx
      · exact Or.inl (Or.inr hv')
    · exact Or.inl (Or.inl hv)
  · obtain ⟨ε, w, hw, hne⟩ := hG1 v
    refine Or.inl ?_
    rw [← hw]
    cases ε
    · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
      · obtain ⟨x, hx, -, -, e, -⟩ := h.inner_left w y hy.symm
        exact hne x hx e
      · obtain ⟨x, hx, -, -, e, -⟩ := h.inner' w y hy.symm
        exact hne x hx e
    · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
      · obtain ⟨x, hx, -, -, e, -⟩ := h.inner w y hy.symm
        exact hne x hx e
      · obtain ⟨x, hx, -, -, e, -⟩ := h.inner_right w y hy.symm
        exact hne x hx e

end IsFourQuarters

end BordismPresentation.SignatureLayer
