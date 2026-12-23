/-
Bordisms all of whose components have genus zero and meet an end.
-/
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.Cylinder
import Canon.Bordism.Glue

/-!
# Bordisms of genus zero

A two-dimensional bordism is of *genus zero* (`BordismB.IsGenusZero`) when each of its components
has genus zero, for every genus datum, and contains a component of one of the two ends.  The
elementary pieces of a Morse decomposition are of this kind.

## Main results

* `BordismB.isGenusZero_ofDiffeo`, `BordismB.isGenusZero_cylinder`, `BordismB.isGenusZero_disc`,
  `BordismB.isGenusZero_cap`, `BordismB.isGenusZero_pants`, `BordismB.isGenusZero_copants`: the
  mapping cylinders, the disc, the cap and the two pairs of pants are of genus zero.
* `BordismB.IsGenusZero.of_equiv`, `BordismB.IsGenusZero.sum`, `BordismB.IsGenusZero.reverse`,
  `BordismB.IsGenusZero.relabelIn`: the class is closed under equivalence, disjoint union,
  reversal and relabelling of the incoming end.
* `BordismB.IsGluing.isGenusZero_of_right`, `BordismB.IsGluing.isGenusZero_of_left`,
  `BordismB.IsGluing.isGenusZero_of_equiv_ofDiffeo_right`: gluing a bordism of genus zero with a
  bordism whose components are cylinders gives a bordism of genus zero.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

/-- Counting in a graph one side of which consists of leaves.  Let the vertices be `V₁ ⊕ V₂`,
let every edge `e` join `s e` and `t e`, with `t` a bijection from the edges to `V₂`, let `κ`
be constant along edges and injective on `V₁`, and let the genus formula of a gluing hold with
genus zero on `V₂`.  Then the genus of the class of a vertex of `V₁` is the genus of that
vertex. -/
theorem genus_eq_of_bijective_right {V₁ V₂ E P : Type*} [Fintype V₁] [Fintype V₂] [Fintype E]
    [DecidableEq P] (s : E → V₁) (t : E → V₂) (κ : V₁ ⊕ V₂ → P) (g₁ : V₁ → ℕ) (g₂ : V₂ → ℕ)
    (gX : P → ℕ) (ht : Bijective t) (hedge : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hinj : ∀ v v', κ (Sum.inl v) = κ (Sum.inl v') → v = v') (hg₂ : ∀ w, g₂ w = 0)
    (hgen : ∀ c, gX c + Fintype.card {v // κ v = c} =
      ∑ v with κ v = c, Sum.elim g₁ g₂ v + Fintype.card {e // κ (Sum.inl (s e)) = c} + 1)
    (v : V₁) : gX (κ (Sum.inl v)) = g₁ v := by
  classical
  have h := hgen (κ (Sum.inl v))
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
    Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  have h1 : ∑ x : V₁, (if κ (Sum.inl x) = κ (Sum.inl v) then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb
      rw [if_neg fun hh => hb (hinj _ _ hh)]
    · simp
  have h2 : ∑ x : V₂, (if κ (Sum.inr x) = κ (Sum.inl v) then 1 else 0) =
      ∑ e : E, if κ (Sum.inl (s e)) = κ (Sum.inl v) then 1 else 0 := by
    rw [← ht.sum_comp]
    exact Finset.sum_congr rfl fun e _ => by rw [hedge]
  have h3 : ∑ x : V₁, (if κ (Sum.inl x) = κ (Sum.inl v) then Sum.elim g₁ g₂ (Sum.inl x) else 0) =
      g₁ v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb
      rw [if_neg fun hh => hb (hinj _ _ hh)]
    · simp
  have h4 : ∑ x : V₂, (if κ (Sum.inr x) = κ (Sum.inl v) then Sum.elim g₁ g₂ (Sum.inr x) else 0) =
      0 := Finset.sum_eq_zero fun x _ => by simp [hg₂]
  rw [h1, h2, h3, h4] at h
  omega

/-- Counting in a graph one side of which consists of leaves, the mirror statement.  Let the
vertices be `V₁ ⊕ V₂`, let `s` be a bijection from the edges to `V₁`, let `κ` be injective on
`V₂`, and let the genus formula of a gluing hold with genus zero on `V₁`.  Then the genus of the
class of a vertex of `V₂` is the genus of that vertex. -/
theorem genus_eq_of_bijective_left {V₁ V₂ E P : Type*} [Fintype V₁] [Fintype V₂] [Fintype E]
    [DecidableEq P] (s : E → V₁) (κ : V₁ ⊕ V₂ → P) (g₁ : V₁ → ℕ) (g₂ : V₂ → ℕ)
    (gX : P → ℕ) (hs : Bijective s)
    (hinj : ∀ w w', κ (Sum.inr w) = κ (Sum.inr w') → w = w') (hg₁ : ∀ v, g₁ v = 0)
    (hgen : ∀ c, gX c + Fintype.card {v // κ v = c} =
      ∑ v with κ v = c, Sum.elim g₁ g₂ v + Fintype.card {e // κ (Sum.inl (s e)) = c} + 1)
    (w : V₂) : gX (κ (Sum.inr w)) = g₂ w := by
  classical
  have h := hgen (κ (Sum.inr w))
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
    Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  have h1 : ∑ x : V₂, (if κ (Sum.inr x) = κ (Sum.inr w) then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hb
      rw [if_neg fun hh => hb (hinj _ _ hh)]
    · simp
  have h2 : ∑ x : V₁, (if κ (Sum.inl x) = κ (Sum.inr w) then 1 else 0) =
      ∑ e : E, if κ (Sum.inl (s e)) = κ (Sum.inr w) then 1 else 0 := by
    rw [← hs.sum_comp]
  have h3 : ∑ x : V₂, (if κ (Sum.inr x) = κ (Sum.inr w) then Sum.elim g₁ g₂ (Sum.inr x) else 0) =
      g₂ w := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hb
      rw [if_neg fun hh => hb (hinj _ _ hh)]
    · simp
  have h4 : ∑ x : V₁, (if κ (Sum.inl x) = κ (Sum.inr w) then Sum.elim g₁ g₂ (Sum.inl x) else 0) =
      0 := Finset.sum_eq_zero fun x _ => by simp [hg₁]
  rw [h1, h2, h3, h4] at h
  omega

variable {M N L M' N' : ClosedOrientedManifold 1}

/-- A two-dimensional bordism is of genus zero when each of its components has genus zero, for
every genus datum, and contains a component of the incoming or of the outgoing end. -/
def IsGenusZero (W : BordismB M N) : Prop :=
  (∀ G : GenusData, ∀ c, G.genus W c = 0) ∧ ∀ c, c ∈ range W.compIn ∪ range W.compOut

/-- An equivalence of bordisms matches their components, compatibly with the components of the
two ends and with every genus. -/
theorem Equiv.exists_connectedComponentsEquiv {W W' : BordismB M N} (h : W.Equiv W') :
    ∃ e : ConnectedComponents W.carrier ≃ ConnectedComponents W'.carrier,
      (∀ a, W'.compIn a = e (W.compIn a)) ∧ (∀ b, W'.compOut b = e (W.compOut b)) ∧
      ∀ G : GenusData, ∀ c, G.genus W' (e c) = G.genus W c := by
  obtain ⟨ψ, hin, hout⟩ := h.exists_homeomorph
  refine ⟨ψ.connectedComponentsEquiv, fun a => ?_, fun b => ?_,
    fun G c => G.genus_homeomorph ψ hin hout c⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    rw [compIn_mk, compIn_mk, Homeomorph.connectedComponentsEquiv_mk]
    exact congrArg _ (hin x).symm
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [compOut_mk, compOut_mk, Homeomorph.connectedComponentsEquiv_mk]
    exact congrArg _ (hout y).symm

/-- A bordism equivalent to a bordism of genus zero is of genus zero. -/
theorem IsGenusZero.of_equiv {W W' : BordismB M N} (hW : IsGenusZero W) (h : W.Equiv W') :
    IsGenusZero W' := by
  obtain ⟨e, hin, hout, hg⟩ := h.exists_connectedComponentsEquiv
  refine ⟨fun G c => ?_, fun c => ?_⟩
  · obtain ⟨c, rfl⟩ := e.surjective c
    rw [hg, hW.1]
  · obtain ⟨c, rfl⟩ := e.surjective c
    rcases hW.2 c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, hin a⟩
    · exact Or.inr ⟨b, hout b⟩

/-- The mapping cylinder of a diffeomorphism is of genus zero. -/
theorem isGenusZero_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : IsGenusZero (ofDiffeo f hf) :=
  ⟨fun G c => G.genus_ofDiffeo f hf c, fun c => Or.inl ((bijective_compIn_ofDiffeo f hf).2 c)⟩

/-- The cylinder is of genus zero. -/
theorem isGenusZero_cylinder (M : ClosedOrientedManifold 1) : IsGenusZero (cylinder M) :=
  isGenusZero_ofDiffeo (Diffeomorph.refl (𝓡 1) M.carrier ∞) (Manifold.Orientation.Preserves.id _)

/-- The reverse of a bordism of genus zero is of genus zero. -/
theorem IsGenusZero.reverse {W : BordismB M N} (hW : IsGenusZero W) : IsGenusZero W.reverse :=
  ⟨fun G c => (G.genus_reverse W c).trans (hW.1 G c), fun c => (hW.2 c).symm⟩

/-- The disc is of genus zero. -/
theorem isGenusZero_disc : IsGenusZero disc := by
  have := connectedSpace_disc
  refine ⟨fun G c => G.genus_disc c, fun c => Or.inr ⟨ConnectedComponents.mk (1 : Circle), ?_⟩⟩
  exact Subsingleton.elim _ _

/-- The cap is of genus zero. -/
theorem isGenusZero_cap : IsGenusZero cap :=
  isGenusZero_disc.reverse

/-- The pair of pants is of genus zero. -/
theorem isGenusZero_pants : IsGenusZero pants := by
  have := connectedSpace_pants
  refine ⟨fun G c => G.genus_pants c, fun c => Or.inr ⟨ConnectedComponents.mk (1 : Circle), ?_⟩⟩
  exact Subsingleton.elim _ _

/-- The reversed pair of pants is of genus zero. -/
theorem isGenusZero_copants : IsGenusZero copants :=
  isGenusZero_pants.reverse

/-- The disjoint union of two bordisms of genus zero is of genus zero. -/
theorem IsGenusZero.sum {W : BordismB M N} {W' : BordismB M' N'} (hW : IsGenusZero W)
    (hW' : IsGenusZero W') : IsGenusZero (W.sum W') := by
  refine ⟨fun G c => ?_, fun c => ?_⟩
  · obtain ⟨x | x, rfl⟩ := ConnectedComponents.surjective_coe c
    · exact (G.genus_sum_inl W W' x).trans (hW.1 G _)
    · exact (G.genus_sum_inr W W' x).trans (hW'.1 G _)
  · obtain ⟨x | x, rfl⟩ := ConnectedComponents.surjective_coe c
    · rcases hW.2 (ConnectedComponents.mk x) with ⟨a, ha⟩ | ⟨b, hb⟩
      · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe a
        exact Or.inl ⟨ConnectedComponents.mk (Sum.inl y),
          congrArg (continuous_inl (Y := W'.carrier)).connectedComponentsMap ha⟩
      · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
        exact Or.inr ⟨ConnectedComponents.mk (Sum.inl y),
          congrArg (continuous_inl (Y := W'.carrier)).connectedComponentsMap hb⟩
    · rcases hW'.2 (ConnectedComponents.mk x) with ⟨a, ha⟩ | ⟨b, hb⟩
      · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe a
        exact Or.inl ⟨ConnectedComponents.mk (Sum.inr y),
          congrArg (continuous_inr (X := W.carrier)).connectedComponentsMap ha⟩
      · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
        exact Or.inr ⟨ConnectedComponents.mk (Sum.inr y),
          congrArg (continuous_inr (X := W.carrier)).connectedComponentsMap hb⟩

/-- In a gluing whose second piece consists of cylinders, two components of the first piece
which lie in the same component of the gluing are equal. -/
theorem IsGluing.compMap_inl_injective {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (hin : Bijective W₂.compIn) (v v' : ConnectedComponents W₁.carrier)
    (hv : h.compMap (Sum.inl v) = h.compMap (Sum.inl v')) : v = v' := by
  have key : ∀ a b : ConnectedComponents W₁.carrier ⊕ ConnectedComponents W₂.carrier,
      Relation.EqvGen (fun a b => ∃ e : ConnectedComponents N.carrier,
        a = Sum.inl (W₁.compOut e) ∧ b = Sum.inr (W₂.compIn e)) a b →
      Sum.elim id (fun w => W₁.compOut ((Equiv.ofBijective _ hin).symm w)) a =
        Sum.elim id (fun w => W₁.compOut ((Equiv.ofBijective _ hin).symm w)) b := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨e, rfl, rfl⟩ := hab
      simp only [Sum.elim_inl, Sum.elim_inr, id]
      exact congrArg _ ((Equiv.ofBijective _ hin).symm_apply_apply e).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key _ _ (h.eqvGen_of_compMap_eq _ _ hv)

/-- In a gluing whose first piece consists of cylinders, two components of the second piece
which lie in the same component of the gluing are equal. -/
theorem IsGluing.compMap_inr_injective {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (hout : Bijective W₁.compOut) (w w' : ConnectedComponents W₂.carrier)
    (hw : h.compMap (Sum.inr w) = h.compMap (Sum.inr w')) : w = w' := by
  have key : ∀ a b : ConnectedComponents W₁.carrier ⊕ ConnectedComponents W₂.carrier,
      Relation.EqvGen (fun a b => ∃ e : ConnectedComponents N.carrier,
        a = Sum.inl (W₁.compOut e) ∧ b = Sum.inr (W₂.compIn e)) a b →
      Sum.elim (fun v => W₂.compIn ((Equiv.ofBijective _ hout).symm v)) id a =
        Sum.elim (fun v => W₂.compIn ((Equiv.ofBijective _ hout).symm v)) id b := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨e, rfl, rfl⟩ := hab
      simp only [Sum.elim_inl, Sum.elim_inr, id]
      exact congrArg _ ((Equiv.ofBijective _ hout).symm_apply_apply e)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key _ _ (h.eqvGen_of_compMap_eq _ _ hw)

/-- Gluing a bordism of genus zero with a bordism which consists of cylinders, on the outgoing
side, gives a bordism of genus zero. -/
theorem IsGluing.isGenusZero_of_right {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (h₁ : IsGenusZero W₁) (hg : ∀ G : GenusData, ∀ c, G.genus W₂ c = 0)
    (hin : Bijective W₂.compIn) (hout : Surjective W₂.compOut) : IsGenusZero X := by
  have hsurj : ∀ c, ∃ v, h.compMap (Sum.inl v) = c := by
    intro c
    obtain ⟨v | w, rfl⟩ := h.compMap_surjective c
    · exact ⟨v, rfl⟩
    · obtain ⟨e, rfl⟩ := hin.2 w
      exact ⟨W₁.compOut e, h.compMap_edge e⟩
  refine ⟨fun G c => ?_, fun c => ?_⟩
  · obtain ⟨v, rfl⟩ := hsurj c
    rw [genus_eq_of_bijective_right W₁.compOut W₂.compIn h.compMap (G.genus W₁) (G.genus W₂)
      (G.genus X) hin h.compMap_edge (h.compMap_inl_injective hin) (hg G) (G.genus_glue h) v]
    exact h₁.1 G v
  · obtain ⟨v, rfl⟩ := hsurj c
    rcases h₁.2 v with ⟨a, rfl⟩ | ⟨e, rfl⟩
    · exact Or.inl ⟨a, (h.compMap_compIn a).symm⟩
    · obtain ⟨b, hb⟩ := hout (W₂.compIn e)
      exact Or.inr ⟨b, by rw [← h.compMap_compOut b, hb, h.compMap_edge e]⟩

/-- Gluing a bordism which consists of cylinders with a bordism of genus zero, on the incoming
side, gives a bordism of genus zero. -/
theorem IsGluing.isGenusZero_of_left {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (h₂ : IsGenusZero W₂) (hg : ∀ G : GenusData, ∀ c, G.genus W₁ c = 0)
    (hout : Bijective W₁.compOut) (hin : Surjective W₁.compIn) : IsGenusZero X := by
  have hsurj : ∀ c, ∃ w, h.compMap (Sum.inr w) = c := by
    intro c
    obtain ⟨v | w, rfl⟩ := h.compMap_surjective c
    · obtain ⟨e, rfl⟩ := hout.2 v
      exact ⟨W₂.compIn e, (h.compMap_edge e).symm⟩
    · exact ⟨w, rfl⟩
  refine ⟨fun G c => ?_, fun c => ?_⟩
  · obtain ⟨w, rfl⟩ := hsurj c
    rw [genus_eq_of_bijective_left W₁.compOut h.compMap (G.genus W₁) (G.genus W₂)
      (G.genus X) hout (h.compMap_inr_injective hout) (hg G) (G.genus_glue h) w]
    exact h₂.1 G w
  · obtain ⟨w, rfl⟩ := hsurj c
    rcases h₂.2 w with ⟨e, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨a, ha⟩ := hin (W₁.compOut e)
      exact Or.inl ⟨a, by rw [← h.compMap_compIn a, ha, h.compMap_edge e]⟩
    · exact Or.inr ⟨b, (h.compMap_compOut b).symm⟩

/-- In a mapping cylinder every component contains exactly one component of the outgoing
end. -/
theorem bijective_compOut_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : Bijective (ofDiffeo f hf).compOut := by
  have h : (ofDiffeo f hf).compOut = (ofDiffeo f hf).compIn ∘
      f.toHomeomorph.connectedComponentsEquiv.symm := by
    funext c
    obtain ⟨c, rfl⟩ := f.toHomeomorph.connectedComponentsEquiv.surjective c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [comp_apply, Equiv.symm_apply_apply, Homeomorph.connectedComponentsEquiv_mk]
    exact compOut_ofDiffeo f hf x
  rw [h]
  exact (bijective_compIn_ofDiffeo f hf).comp (Equiv.bijective _)

/-- Relabelling the incoming end of a bordism of genus zero gives a bordism of genus zero. -/
theorem IsGenusZero.relabelIn {W : BordismB M N} (hW : IsGenusZero W)
    (f : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier) (hf : M'.orientation.Preserves M.orientation f) :
    IsGenusZero (W.relabelIn f hf) := by
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing (BordismB.ofDiffeo f hf) W
  exact (h.isGenusZero_of_left hW (fun G c => G.genus_ofDiffeo f hf c)
    (bijective_compOut_ofDiffeo f hf) (bijective_compIn_ofDiffeo f hf).2).of_equiv
    h.equiv_relabelIn_of_ofDiffeo

/-- Gluing a bordism of genus zero with a bordism equivalent to a mapping cylinder, on the
outgoing side, gives a bordism of genus zero. -/
theorem IsGluing.isGenusZero_of_equiv_ofDiffeo_right {W₁ : BordismB M N} {W₂ : BordismB N L}
    {X : BordismB M L} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) (h₁ : IsGenusZero W₁)
    {ψ : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L.carrier} {hψ : N.orientation.Preserves L.orientation ψ}
    (h₂ : W₂.Equiv (ofDiffeo ψ hψ)) : IsGenusZero X := by
  obtain ⟨e, hin, hout, hg⟩ := h₂.symm.exists_connectedComponentsEquiv
  have hin' : W₂.compIn = e ∘ (ofDiffeo ψ hψ).compIn := funext hin
  have hout' : W₂.compOut = e ∘ (ofDiffeo ψ hψ).compOut := funext hout
  refine h.isGenusZero_of_right h₁ (fun G c => ?_) ?_ ?_
  · obtain ⟨c, rfl⟩ := e.surjective c
    rw [hg, G.genus_ofDiffeo]
  · rw [hin']
    exact e.bijective.comp (bijective_compIn_ofDiffeo ψ hψ)
  · rw [hout']
    exact e.surjective.comp (bijective_compOut_ofDiffeo ψ hψ).2

end BordismB
