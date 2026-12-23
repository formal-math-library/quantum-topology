/-
The value of a side does not change along symmetries of its composite.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Matching
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Spheres

/-!
# The invariance of the value of a side

A diffeomorphism of the incoming surface which keeps the composite of a side permutes spheres
linked to one point and is homotopic to the identity elsewhere.  Two such spheres are exchanged by
a diffeomorphism which keeps the composite and the value: directly if the first handle joins them,
through the second handle if the first is away from both, and otherwise through the opposite side
or through a square over the components concerned.  So every such diffeomorphism keeps the value.

## Main results

* `BordismPresentation.Surgery.Side.exists_exchange`: two linked spheres exchanged.
* `BordismPresentation.Surgery.Side.mapOf_comp_value`: the invariance.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {K L M : ClosedOrientedManifold 2}

/-- A diffeomorphism carries spheres to spheres. -/
theorem isOfType_zero_apply (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) {z : K.carrier}
    (h : Surface.IsOfType (connectedComponent z) 0 0 0) :
    Surface.IsOfType (connectedComponent (f z)) 0 0 0 :=
  h.of_homeomorph
    (f.toHomeomorph.subtype fun _ => (apply_mem_connectedComponent f.toHomeomorph).symm)

/-- A map which keeps the components kept by `f` and one more moves fewer components. -/
theorem natCard_moved_lt {f g : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier}
    (hmono : ∀ y, f y ∈ connectedComponent y → g y ∈ connectedComponent y)
    (hlt : ∃ y, f y ∉ connectedComponent y ∧ g y ∈ connectedComponent y) :
    Nat.card {c : ConnectedComponents K.carrier // ConnectedComponents.mk (g c.out) ≠ c} <
      Nat.card {c : ConnectedComponents K.carrier // ConnectedComponents.mk (f c.out) ≠ c} := by
  have : LocallyConnectedSpace K.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) K.carrier
  have : Finite (ConnectedComponents K.carrier) := finite_of_compact_of_discrete
  have hmk : ∀ (g : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) (y : K.carrier),
      ConnectedComponents.mk (g (ConnectedComponents.mk y).out) = ConnectedComponents.mk y ↔
        g y ∈ connectedComponent y := fun g y => by
    rw [ConnectedComponents.coe_eq_coe']
    have hy : g y ∈ connectedComponent (g (ConnectedComponents.mk y).out) :=
      (apply_mem_connectedComponent g.toHomeomorph).2 (mem_connectedComponent_symm
        (ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq (ConnectedComponents.mk y))))
    exact ⟨fun h => mem_connectedComponent_trans h hy,
      fun h => mem_connectedComponent_trans h (mem_connectedComponent_symm hy)⟩
  obtain ⟨z, hz, hgz⟩ := hlt
  refine Set.ncard_lt_ncard ⟨fun c hc hfc => ?_, fun hss => ?_⟩ (Set.toFinite _)
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact hc ((hmk g y).2 (hmono y ((hmk f y).1 hfc)))
  · exact (hss fun e => hz ((hmk f z).1 e)) ((hmk g z).2 hgz)

namespace Side

variable {X : K ⟶ M} {a b : C(Circle, M.carrier)}

/-- A diffeomorphism of the incoming surface which keeps the composite and the value. -/
def IsSymmetry (S : StandardPieces D Z) (Q : Side X a b)
    (τ : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) : Prop :=
  ∃ hτ : K.orientation.Preserves K.orientation τ, (Hom.ofDiffeo τ hτ : K ⟶ K) ≫ X = X ∧
    S.mapOf _ (diffeoClasses.ofDiffeo τ hτ) ≫ Q.value S = Q.value S

end Side

namespace Side

variable {X : K ⟶ M} {a b : C(Circle, M.carrier)} {S : StandardPieces D Z} {Q : Side X a b}
  {z z' : K.carrier}

/-- Symmetries compose. -/
theorem IsSymmetry.trans {f g : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier} (hf : Q.IsSymmetry S f)
    (hg : Q.IsSymmetry S g) : Q.IsSymmetry S (f.trans g) := by
  obtain ⟨hf, ef, vf⟩ := hf
  obtain ⟨hg, eg, vg⟩ := hg
  refine ⟨preserves_trans hf hg, ?_, ?_⟩
  · rw [← ofDiffeo_comp f hf g hg, Category.assoc, eg, ef]
  · rw [← StandardPieces.mapOf_trans (S := S) f hf g hg, Category.assoc, vg, vf]

/-- The identity is a symmetry. -/
theorem isSymmetry_refl : Q.IsSymmetry S (Diffeomorph.refl (𝓡 2) K.carrier ∞) :=
  ⟨preserves_refl K, ofDiffeo_refl_comp X,
    by rw [S.mapOf_ofDiffeo_eq_id (Hom.ofDiffeo_refl _), Category.id_comp]⟩

/-- A diffeomorphism which keeps the first handle is a symmetry. -/
theorem isSymmetry_of_comp_fst {τ : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier}
    {hτ : K.orientation.Preserves K.orientation τ}
    (h : (Hom.ofDiffeo τ hτ : K ⟶ K) ≫ Q.fst = Q.fst) : Q.IsSymmetry S τ := by
  refine ⟨hτ, ?_, ?_⟩
  · rw [← Q.comp_eq, ← Category.assoc, h]
  · have e := S.natural_el τ hτ (Diffeomorph.refl (𝓡 2) Q.middle.carrier ∞) (preserves_refl _)
      (p := .one Q.belt₁ Q.isBelt_fst) (q := .one Q.belt₁ Q.isBelt_fst)
      ⟨(congrArg (Q.fst ≫ ·) (Hom.ofDiffeo_refl _)).trans ((Category.comp_id _).trans h.symm),
        rfl, .none, .some (SameCircle.refl _)⟩
    rw [S.mapOf_ofDiffeo_eq_id (Hom.ofDiffeo_refl _), Category.comp_id] at e
    rw [value, ← Category.assoc, ← e]

/-- Two spheres joined by the first handle are exchanged by a symmetry. -/
theorem exists_exchange_of_linked_fst {w : Q.middle.carrier} (hz : Linked Q.fst z w)
    (hz' : Linked Q.fst z' w) (hne : z' ∉ connectedComponent z)
    (hs : Surface.IsOfType (connectedComponent z) 0 0 0)
    (hs' : Surface.IsOfType (connectedComponent z') 0 0 0) :
    ∃ τ, Q.IsSymmetry S τ ∧ τ z ∈ connectedComponent z' ∧ τ z' ∈ connectedComponent z ∧
      ∀ y, y ∉ connectedComponent z → y ∉ connectedComponent z' → τ y = y := by
  obtain ⟨τ, hτ, h₁, h₂, h₃, h⟩ := Q.isBelt_fst.exists_exchange hz hz' hne hs hs'
  exact ⟨τ, isSymmetry_of_comp_fst h, h₁, h₂, h₃⟩

/-- A diffeomorphism which permutes the feet of the first handle, moving only spheres, keeps them
after a symmetry which fixes the other components. -/
theorem exists_keep_feet (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier)
    (hfeet : ∀ y, Linked Q.fst y (Q.belt₁ 1) → Linked Q.fst (f y) (Q.belt₁ 1))
    (hsph : ∀ y, Linked Q.fst y (Q.belt₁ 1) → f y ∉ connectedComponent y →
      Surface.IsOfType (connectedComponent y) 0 0 0) :
    ∃ e, Q.IsSymmetry S e ∧
      (∀ y, Linked Q.fst y (Q.belt₁ 1) → f (e y) ∈ connectedComponent y) ∧
      ∀ y, ¬Linked Q.fst y (Q.belt₁ 1) → e y ∈ connectedComponent y := by
  by_cases hk : ∀ y, Linked Q.fst y (Q.belt₁ 1) → f y ∈ connectedComponent y
  · exact ⟨_, isSymmetry_refl, hk, fun _ _ => mem_connectedComponent⟩
  push Not at hk
  obtain ⟨y₀, hy, hne⟩ := hk
  have hs := hsph y₀ hy hne
  obtain ⟨e, he, h₁, h₂, h₃⟩ := exists_exchange_of_linked_fst hy (hfeet y₀ hy) hne hs
    (isOfType_zero_apply f hs) (S := S)
  have hf : ∀ {p q}, p ∈ connectedComponent q → f p ∈ connectedComponent (f q) := fun h =>
    (apply_mem_connectedComponent f.toHomeomorph).2 h
  have he' : ∀ {p q}, p ∈ connectedComponent q → e p ∈ connectedComponent (e q) := fun h =>
    (apply_mem_connectedComponent e.toHomeomorph).2 h
  -- the second foot goes back to the first
  have hback : f (f y₀) ∈ connectedComponent y₀ := by
    refine (Q.isBelt_fst.mem_or_mem hy (hfeet y₀ hy) (hfeet _ (hfeet y₀ hy)) hne).resolve_right
      fun h => hne ((apply_mem_connectedComponent f.toHomeomorph).1 h)
  refine ⟨e, he, fun y hl => ?_, fun y hl => ?_⟩
  · rcases Q.isBelt_fst.mem_or_mem hy (hfeet y₀ hy) hl hne with h | h
    · exact mem_connectedComponent_trans (mem_connectedComponent_symm h)
        (mem_connectedComponent_trans hback (hf (mem_connectedComponent_trans h₁ (he' h))))
    · exact mem_connectedComponent_trans (mem_connectedComponent_symm h)
        (hf (mem_connectedComponent_trans h₂ (he' h)))
  · have e' := h₃ y (fun h => hl (hy.congr h mem_connectedComponent))
      fun h => hl ((hfeet y₀ hy).congr h mem_connectedComponent)
    rw [e']
    exact mem_connectedComponent

/-- Two spheres away from the first handle joined by the second are exchanged by a symmetry. -/
theorem exists_exchange_of_not_linked {l l' : Q.middle.carrier} (hzl : Linked Q.fst z l)
    (hzl' : Linked Q.fst z' l') (hl : l' ∉ connectedComponent l) {w : M.carrier}
    (hlw : Linked Q.snd l w) (hlw' : Linked Q.snd l' w)
    (hb : ¬Linked Q.fst z (Q.belt₁ 1)) (hb' : ¬Linked Q.fst z' (Q.belt₁ 1))
    (hs : Surface.IsOfType (connectedComponent z) 0 0 0)
    (hs' : Surface.IsOfType (connectedComponent z') 0 0 0) :
    ∃ τ, Q.IsSymmetry S τ ∧ τ z ∈ connectedComponent z' ∧ τ z' ∈ connectedComponent z ∧
      ∀ y, y ∉ connectedComponent z → y ∉ connectedComponent z' → τ y ∈ connectedComponent y := by
  obtain ⟨s, hs₀, h₁, h₂, h₃, hsy⟩ := Q.isBelt_snd.exists_exchange hlw hlw' hl
    (Q.isBelt_fst.isOfType_zero_of_linked hb hzl hs)
    (Q.isBelt_fst.isOfType_zero_of_linked hb' hzl' hs')
  have hfix : ∀ u, s (Q.belt₁ u) = Q.belt₁ u := fun u => by
    have hu : Q.belt₁ u ∈ connectedComponent (Q.belt₁ 1) :=
      (isPreconnected_range Q.belt₁.continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨u, rfl⟩
    have key : ∀ {y m}, Linked Q.fst y m → ¬Linked Q.fst y (Q.belt₁ 1) →
        Q.belt₁ u ∉ connectedComponent m := fun hy hn h => hn (hy.congr mem_connectedComponent
      (mem_connectedComponent_trans h (mem_connectedComponent_symm hu)))
    exact h₃ _ (key hzl hb) (key hzl' hb')
  obtain ⟨f, hf, ht⟩ := exists_isTranslate_one_of_sameCircle Q.isBelt_fst Q.isBelt_fst s hs₀
    (.inl (by
      rw [show (s.toHomeomorph : C(Q.middle.carrier, Q.middle.carrier)).comp Q.belt₁ = Q.belt₁ from
        ContinuousMap.ext hfix]))
  have hgood : Q.IsSymmetry S f := by
    refine ⟨hf, ?_, ?_⟩
    · rw [← Q.comp_eq, ← Category.assoc, ← ht.comm, Category.assoc, hsy]
    · have e := S.natural_el s hs₀ (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M)
        (p := .one Q.belt₂ Q.isBelt_snd) (q := .one Q.belt₂ Q.isBelt_snd)
        ⟨(congrArg (Q.snd ≫ ·) (Hom.ofDiffeo_refl _)).trans ((Category.comp_id _).trans hsy.symm),
          rfl, .none, .some (SameCircle.refl _)⟩
      rw [S.mapOf_ofDiffeo_eq_id (Hom.ofDiffeo_refl _), Category.comp_id] at e
      rw [value, ← Category.assoc, ← S.natural_el f hf s hs₀ ht, Category.assoc, ← e]
  -- linking before and after
  have hlink : ∀ {y m}, Linked Q.fst y m → Linked Q.fst (f y) (s m) := fun h => h.translate ht.comm
  have hlb : ∀ y, Linked Q.fst y (Q.belt₁ 1) → Linked Q.fst (f y) (Q.belt₁ 1) := fun y h =>
    hfix 1 ▸ hlink h
  obtain ⟨hgo, hfX, -⟩ := id hgood
  obtain ⟨e, he, hkeep, hoff⟩ := exists_keep_feet f hlb (fun y _ hy => by
    by_contra hns
    exact hy (Q.mem_connectedComponent_of_comp_eq hfX hns)) (S := S)
  have hf' : ∀ {p q}, p ∈ connectedComponent q → f p ∈ connectedComponent (f q) := fun h =>
    (apply_mem_connectedComponent f.toHomeomorph).2 h
  refine ⟨e.trans f, he.trans hgood, ?_, ?_, fun y hy hy' => ?_⟩
  · refine mem_connectedComponent_trans ?_ (hf' (hoff z hb))
    exact Q.isBelt_fst.mem_of_linked hzl'
      ((hlink hzl).congr mem_connectedComponent (mem_connectedComponent_symm h₁)) hb'
  · refine mem_connectedComponent_trans ?_ (hf' (hoff z' hb'))
    exact Q.isBelt_fst.mem_of_linked hzl
      ((hlink hzl').congr mem_connectedComponent (mem_connectedComponent_symm h₂)) hb
  · by_cases hl' : Linked Q.fst y (Q.belt₁ 1)
    · exact hkeep y hl'
    · refine mem_connectedComponent_trans ?_ (hf' (hoff y hl'))
      obtain ⟨m, hm⟩ := Q.isBelt_fst.exists_linked y
      have hsm : s m = m := h₃ m
        (fun h => hy (Q.isBelt_fst.mem_of_linked hzl
          (hm.congr mem_connectedComponent (mem_connectedComponent_symm h)) hb))
        fun h => hy' (Q.isBelt_fst.mem_of_linked hzl'
          (hm.congr mem_connectedComponent (mem_connectedComponent_symm h)) hb')
      exact Q.isBelt_fst.mem_of_linked hm (hsm ▸ hlink hm) hl'

/-- A foot and another component joined by the second handle are exchanged through a square over
the two pairs of components. -/
theorem exists_exchange_of_square (hsq : ∀ p q : Bool → K.carrier, HasSquareOver S p q)
    (Q : Side X a b) (hab : Apart (some a) (some b)) {t : K.carrier}
    (hz : Linked Q.fst z (Q.belt₁ 1)) (hr : Linked Q.fst t (Q.belt₁ 1))
    (hrz : t ∉ connectedComponent z) (hb' : ¬Linked Q.fst z' (Q.belt₁ 1))
    {l l' : Q.middle.carrier} (hzl : Linked Q.fst z l) (hzl' : Linked Q.fst z' l')
    (hl : l' ∉ connectedComponent l) (hlb : Linked Q.snd l (Q.belt₂ 1))
    (hlb' : Linked Q.snd l' (Q.belt₂ 1)) (hne : z' ∉ connectedComponent z)
    (hs : Surface.IsOfType (connectedComponent z) 0 0 0)
    (hs' : Surface.IsOfType (connectedComponent z') 0 0 0) :
    ∃ τ, Q.IsSymmetry S τ ∧ τ z ∈ connectedComponent z' ∧ τ z' ∈ connectedComponent z ∧
      ∀ y, y ∉ connectedComponent z → y ∉ connectedComponent z' → τ y ∈ connectedComponent y := by
  let p : Bool → K.carrier := fun i => bif i then t else z
  let q : Bool → K.carrier := fun i => bif i then z' else z
  obtain ⟨M', X₀, u, v, A, B, huv, hV, -, hm, -, hA, hB⟩ := hsq p q
  have hQ : StandsOn Q.fst Q.belt₁ p :=
    .of_linked Q.isBelt_fst (fun i => by cases i; exacts [hz, hr]) hrz
  have hQq : Q.HasFeetOver q := fun y => by
    refine ((StandsOn.of_linked Q.isBelt_snd (p := fun i => bif i then l' else l)
      (fun i => by cases i; exacts [hlb, hlb']) hl) y).trans (exists_congr fun i => ?_)
    have hi : Linked Q.fst (q i) (bif i then l' else l) := by cases i; exacts [hzl, hzl']
    exact ⟨fun h => hi.congr mem_connectedComponent h, fun h => hi.mem Q.isBelt_fst.separated h⟩
  have hAq : A.HasFeetOver q := fun y =>
    ⟨A.exists_linked_of_linked_snd B hm.1 hB, fun ⟨i, hi⟩ => A.linked_snd_of_linked B hB hi⟩
  have hq : ¬OnPair p (q true) := fun h => hb' ((hQ z').2 h)
  obtain ⟨f₂, hf₂, g₁, hg₁, g₂, hg₂, ht₁, ht₂, -, hoffp⟩ :=
    Q.exists_isTranslate_of_sphere A hab huv hQ hA hQq hAq hrz (j := false) hs (i₀ := true) hq
      ⟨false, mem_connectedComponent⟩ hs'
  have hgb : A.belt₁ 1 ∈ connectedComponent (g₁ (Q.belt₁ 1)) := by
    obtain ⟨hc⟩ := ht₁.outCircle
    exact mem_connectedComponent_of_sameCircle hc
  have hfeet : ∀ y, Linked Q.fst y (Q.belt₁ 1) → Linked A.fst (f₂ y) (A.belt₁ 1) := fun y hy =>
    (hy.translate ht₁.comm).congr mem_connectedComponent hgb
  obtain ⟨e, he, hkeep, hoff⟩ := exists_keep_feet (S := S) (Q := Q) f₂
    (fun y hy => (hQ _).2 ((hA _).1 (hfeet y hy))) fun y hy hm => by
      obtain ⟨i, hi⟩ := (hQ y).1 hy
      obtain ⟨j, hj⟩ := (hA _).1 (hfeet y hy)
      cases i
      · exact connectedComponent_eq hi ▸ hs
      cases j
      · have h' : Surface.IsOfType (connectedComponent (f₂ y)) 0 0 0 :=
          connectedComponent_eq hj ▸ hs
        have h'' := isOfType_zero_apply f₂.symm h'
        rwa [f₂.symm_apply_apply] at h''
      · exact absurd (mem_connectedComponent_trans (mem_connectedComponent_symm hi) hj) hm
  obtain ⟨hev, heX, heV⟩ := id he
  let f := e.trans f₂
  have hf : K.orientation.Preserves K.orientation f := preserves_trans hev hf₂
  have hfc : ∀ y, f y ∈ connectedComponent y := fun y => by
    by_cases hy : Linked Q.fst y (Q.belt₁ 1)
    · exact hkeep y hy
    · exact mem_connectedComponent_trans (hoffp y fun h => hy ((hQ y).2 h))
        ((apply_mem_connectedComponent f₂.toHomeomorph).2 (hoff y hy))
  have hfX : X ≫ (Hom.ofDiffeo g₂ hg₂ : M ⟶ M') = (Hom.ofDiffeo f hf : K ⟶ K) ≫ X₀ := by
    rw [← ofDiffeo_comp e hev f₂ hf₂, Category.assoc,
      ← Q.comp_eq_of_translate A ht₁.comm ht₂.comm, ← Category.assoc, heX]
  have hfV : Q.value S ≫ S.mapOf _ (diffeoClasses.ofDiffeo g₂ hg₂) =
      S.mapOf _ (diffeoClasses.ofDiffeo f hf) ≫ A.value S := by
    rw [← StandardPieces.mapOf_trans (S := S) e hev f₂ hf₂, Category.assoc,
      ← value_comp_mapOf S Q A ht₁ ht₂, ← Category.assoc, heV]
  -- the exchange at the square, carried back
  obtain ⟨τ, ⟨hτ, hτX, hτV⟩, h₁, h₂, h₃⟩ := exists_exchange_of_linked_fst (S := S) (Q := B)
    (hB.linked false) (hB.linked true) hne hs hs'
  replace hτV : S.mapOf _ (diffeoClasses.ofDiffeo τ hτ) ≫ A.value S = A.value S := by
    rw [hV]; exact hτV
  have hf' : K.orientation.Preserves K.orientation f.symm := preserves_symm f hf
  have hfs : ∀ y, f.symm y ∈ connectedComponent y := fun y =>
    mem_connectedComponent_symm (by simpa using hfc (f.symm y))
  have key : ∀ {p q}, τ p ∈ connectedComponent q → f.symm (τ (f p)) ∈ connectedComponent q :=
    fun {p q} h => mem_connectedComponent_trans (mem_connectedComponent_trans h
      ((apply_mem_connectedComponent τ.toHomeomorph).2 (hfc p))) (hfs _)
  refine ⟨(f.trans τ).trans f.symm, ⟨preserves_trans (preserves_trans hf hτ) hf', ?_, ?_⟩,
    key h₁, key h₂, fun y hy hy' => key (by rw [h₃ y hy hy']; exact mem_connectedComponent)⟩
  · refine (cancel_mono (ClosedOrientedManifold.isoOfDiffeo g₂ hg₂).hom).1 ?_
    show (_ ≫ X) ≫ (Hom.ofDiffeo g₂ hg₂ : M ⟶ M') = X ≫ (Hom.ofDiffeo g₂ hg₂ : M ⟶ M')
    rw [Category.assoc, hfX, ← ofDiffeo_comp (f.trans τ) (preserves_trans hf hτ) f.symm hf',
      ← ofDiffeo_comp f hf τ hτ, Category.assoc, Category.assoc]
    refine congrArg ((Hom.ofDiffeo f hf : K ⟶ K) ≫ ·) (Eq.trans ?_ hτX)
    exact congrArg ((Hom.ofDiffeo τ hτ : K ⟶ K) ≫ ·)
      ((ClosedOrientedManifold.isoOfDiffeo f hf).inv_hom_id_assoc X₀)
  · have hc₂ : ∀ {P} {p q : P ⟶ S.objOf M}, p ≫ S.mapOf _ (diffeoClasses.ofDiffeo g₂ hg₂) =
        q ≫ S.mapOf _ (diffeoClasses.ofDiffeo g₂ hg₂) → p = q := fun {P p q} h => by
      have := congrArg (· ≫ S.mapOf _ (diffeoClasses.ofDiffeo g₂.symm (preserves_symm g₂ hg₂))) h
      simpa only [Category.assoc, S.mapOf_comp_symm, Category.comp_id] using this
    refine hc₂ ?_
    rw [Category.assoc, hfV,
      ← StandardPieces.mapOf_trans (S := S) (f.trans τ) (preserves_trans hf hτ) f.symm hf',
      ← StandardPieces.mapOf_trans (S := S) f hf τ hτ, Category.assoc, Category.assoc]
    refine congrArg (S.mapOf _ (diffeoClasses.ofDiffeo f hf) ≫ ·) (Eq.trans ?_ hτV)
    refine congrArg (S.mapOf _ (diffeoClasses.ofDiffeo τ hτ) ≫ ·) ?_
    have := S.mapOf_comp_symm f.symm hf'
    rw [← Category.assoc]
    exact (congrArg (· ≫ A.value S) this).trans (Category.id_comp _)

/-- A loop of the first handle and a component joined to it by the second are exchanged: the
opposite side joins them by its first handle. -/
theorem exists_exchange_of_opposite (Q : Side X a b) {N : Side X b a}
    (hV : N.value S = Q.value S)
    (hN : ∀ t l, Linked Q.fst t l → Linked Q.snd l (Q.belt₂ 1) →
      (∀ t', Linked Q.fst t' l → t' ∈ connectedComponent t) → Linked N.fst t (N.belt₁ 1))
    (hloop : ∀ y, Linked Q.fst y (Q.belt₁ 1) → y ∈ connectedComponent z)
    (hb' : ¬Linked Q.fst z' (Q.belt₁ 1)) {l l' : Q.middle.carrier} (hzl : Linked Q.fst z l)
    (hzl' : Linked Q.fst z' l') (hlb : Linked Q.snd l (Q.belt₂ 1))
    (hlb' : Linked Q.snd l' (Q.belt₂ 1)) (hne : z' ∉ connectedComponent z)
    (hs : Surface.IsOfType (connectedComponent z) 0 0 0)
    (hs' : Surface.IsOfType (connectedComponent z') 0 0 0) :
    ∃ τ, Q.IsSymmetry S τ ∧ τ z ∈ connectedComponent z' ∧ τ z' ∈ connectedComponent z ∧
      ∀ y, y ∉ connectedComponent z → y ∉ connectedComponent z' → τ y ∈ connectedComponent y := by
  have h₀ : Linked N.fst z (N.belt₁ 1) := hN z l hzl hlb fun t ht => by
    by_cases hb : Linked Q.fst t (Q.belt₁ 1)
    · exact hloop t hb
    · exact mem_connectedComponent_symm (Q.isBelt_fst.mem_of_linked ht hzl hb)
  have h₀' : Linked N.fst z' (N.belt₁ 1) := hN z' l' hzl' hlb' fun t ht =>
    Q.isBelt_fst.mem_of_linked hzl' ht hb'
  obtain ⟨τ, ⟨hτ, hX, hτV⟩, h₁, h₂, h₃⟩ :=
    exists_exchange_of_linked_fst (S := S) h₀ h₀' hne hs hs'
  refine ⟨τ, ⟨hτ, hX, hV ▸ hτV⟩, h₁, h₂, fun y hy hy' => ?_⟩
  rw [h₃ y hy hy']
  exact mem_connectedComponent

/-- **Two linked spheres are exchanged** by a diffeomorphism which keeps the composite and the
value, and the other components. -/
theorem exists_exchange
    (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
    (Q : Side X a b) (hab : Apart (some a) (some b))
    {w : M.carrier} (hzw : Linked X z w) (hzw' : Linked X z' w)
    (hne : z' ∉ connectedComponent z) (hs : Surface.IsOfType (connectedComponent z) 0 0 0)
    (hs' : Surface.IsOfType (connectedComponent z') 0 0 0) :
    ∃ τ, Q.IsSymmetry S τ ∧ τ z ∈ connectedComponent z' ∧ τ z' ∈ connectedComponent z ∧
      ∀ y, y ∉ connectedComponent z → y ∉ connectedComponent z' → τ y ∈ connectedComponent y := by
  obtain ⟨l, hzl⟩ := Q.isBelt_fst.exists_linked z
  obtain ⟨l', hzl'⟩ := Q.isBelt_fst.exists_linked z'
  by_cases hl : l' ∈ connectedComponent l
  · obtain ⟨τ, hτ, h₁, h₂, h₃⟩ := exists_exchange_of_linked_fst (S := S) hzl
      (hzl'.congr mem_connectedComponent (mem_connectedComponent_symm hl)) hne hs hs'
    exact ⟨τ, hτ, h₁, h₂, fun y hy hy' => by rw [h₃ y hy hy']; exact mem_connectedComponent⟩
  have hlw : Linked Q.snd l w :=
    Linked.of_comp Q.isBelt_fst.separated hzl (Q.comp_eq.symm ▸ hzw)
  have hlw' : Linked Q.snd l' w :=
    Linked.of_comp Q.isBelt_fst.separated hzl' (Q.comp_eq.symm ▸ hzw')
  have hlb : Linked Q.snd l (Q.belt₂ 1) :=
    by_contra fun h => hl (Q.isBelt_snd.mem_of_linked hlw hlw' h)
  have hlb' : Linked Q.snd l' (Q.belt₂ 1) :=
    by_contra fun h => hl (mem_connectedComponent_symm (Q.isBelt_snd.mem_of_linked hlw' hlw h))
  have key : ∀ {y y' : K.carrier} {m m' : Q.middle.carrier}, Linked Q.fst y m →
      Linked Q.fst y' m' → Linked Q.snd m (Q.belt₂ 1) → Linked Q.snd m' (Q.belt₂ 1) →
      m' ∉ connectedComponent m → y' ∉ connectedComponent y → Linked Q.fst y (Q.belt₁ 1) →
      Surface.IsOfType (connectedComponent y) 0 0 0 →
      Surface.IsOfType (connectedComponent y') 0 0 0 →
      ∃ τ, Q.IsSymmetry S τ ∧ τ y ∈ connectedComponent y' ∧ τ y' ∈ connectedComponent y ∧
        ∀ u, u ∉ connectedComponent y → u ∉ connectedComponent y' →
          τ u ∈ connectedComponent u := by
    intro y y' m m' hy hy' hm hm' hmne hyne hb hys hys'
    have hb' : ¬Linked Q.fst y' (Q.belt₁ 1) := fun h => hmne (mem_connectedComponent_trans
      (hy.mem Q.isBelt_fst.separated hb)
      (mem_connectedComponent_symm (hy'.mem Q.isBelt_fst.separated h)))
    by_cases hloop : ∀ u, Linked Q.fst u (Q.belt₁ 1) → u ∈ connectedComponent y
    · obtain ⟨N, hV, -, -, hN⟩ := exists_opposite hsq Q hab (.inr (.inr fun u u' hu hu' =>
        mem_connectedComponent_trans (mem_connectedComponent_symm (hloop u hu)) (hloop u' hu')))
      exact exists_exchange_of_opposite Q hV hN hloop hb' hy hy' hm hm' hyne hys hys'
    push Not at hloop
    obtain ⟨t, ht, hty⟩ := hloop
    exact exists_exchange_of_square (hsq K) Q hab hb ht hty hb' hy hy' hmne hm hm' hyne hys hys'
  by_cases hb : Linked Q.fst z (Q.belt₁ 1)
  · exact key hzl hzl' hlb hlb' hl hne hb hs hs'
  by_cases hb' : Linked Q.fst z' (Q.belt₁ 1)
  · obtain ⟨τ, hτ, h₁, h₂, h₃⟩ := key hzl' hzl hlb' hlb
      (fun h => hl (mem_connectedComponent_symm h)) (fun h => hne (mem_connectedComponent_symm h))
      hb' hs' hs
    exact ⟨τ, hτ, h₂, h₁, fun y hy hy' => h₃ y hy' hy⟩
  exact exists_exchange_of_not_linked hzl hzl' hl hlw hlw' hb hb' hs hs'

/-- **The value does not change along symmetries of the composite.** -/
theorem mapOf_comp_value
    (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
    (Q : Side X a b) (hab : Apart (some a) (some b))
    {f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier} {hf : K.orientation.Preserves K.orientation f}
    (h : (Hom.ofDiffeo f hf : K ⟶ K) ≫ X = X) :
    S.mapOf _ (diffeoClasses.ofDiffeo f hf) ≫ Q.value S = Q.value S := by
  generalize hn : Nat.card {c : ConnectedComponents K.carrier //
    ConnectedComponents.mk (f c.out) ≠ c} = n
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hkeep : ∀ y, f y ∈ connectedComponent y
    · obtain ⟨W, e⟩ := Hom.exists_rep X
      subst e
      rw [S.mapOf_ofDiffeo_eq_id (ofDiffeo_eq_id_of_homotopic hf
        ((actsThroughTracks_of_comp_eq (Q.isAscending rfl) h).homotopic_id hf hkeep)),
        Category.id_comp]
    push Not at hkeep
    obtain ⟨z, hz⟩ := hkeep
    have hs : Surface.IsOfType (connectedComponent z) 0 0 0 :=
      by_contra fun hns => hz (Q.mem_connectedComponent_of_comp_eq h hns)
    obtain ⟨l, hzl⟩ := Q.isBelt_fst.exists_linked z
    obtain ⟨w, hlw⟩ := Q.isBelt_snd.exists_linked l
    have hzw : Linked X z w := Q.comp_eq ▸ hzl.comp hlw
    have hzw' : Linked X (f z) w := hzw.translate
      (g := Diffeomorph.refl (𝓡 2) M.carrier ∞) (hg := preserves_refl M)
      (((congrArg (X ≫ ·) (Hom.ofDiffeo_refl _)).trans (Category.comp_id X)).trans h.symm)
    obtain ⟨τ, ⟨hτ, hτX, hτV⟩, h₁, h₂, h₃⟩ :=
      exists_exchange hsq Q hab hzw hzw' hz hs (isOfType_zero_apply f hs)
    have hfτ : (Hom.ofDiffeo (f.trans τ) (preserves_trans hf hτ) : K ⟶ K) ≫ X = X := by
      rw [← ofDiffeo_comp f hf τ hτ, Category.assoc, hτX, h]
    suffices hlt : Nat.card {c : ConnectedComponents K.carrier //
        ConnectedComponents.mk ((f.trans τ) c.out) ≠ c} < n by
      have e := ih _ hlt hfτ rfl
      rwa [← StandardPieces.mapOf_trans (S := S) f hf τ hτ, Category.assoc, hτV] at e
    -- the components kept by `f` are kept, and that of `z` as well
    have hmono : ∀ y, f y ∈ connectedComponent y → τ (f y) ∈ connectedComponent y := fun y hy => by
      have hyz : y ∉ connectedComponent z := fun hm => hz (mem_connectedComponent_trans
        (mem_connectedComponent_trans hm hy)
        ((apply_mem_connectedComponent f.toHomeomorph).2 (mem_connectedComponent_symm hm)))
      refine mem_connectedComponent_trans (h₃ y hyz fun hm => hyz ?_)
        ((apply_mem_connectedComponent τ.toHomeomorph).2 hy)
      exact (apply_mem_connectedComponent f.toHomeomorph).1
        (mem_connectedComponent_trans hm hy)
    exact hn ▸ natCard_moved_lt hmono ⟨z, hz, h₂⟩

end Side

end BordismPresentation.Surgery
