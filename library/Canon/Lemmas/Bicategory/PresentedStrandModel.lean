/-
Strand models of 2-categories given by generators and relations.
-/
import Canon.Lemmas.Bicategory.PresentedStateModel

/-!
# Strand models of presented 2-categories

A strand model of a presented 2-category puts one label on every strand: a state of a word is a
list of labels, one allowed label for every letter. A generator `g` has a local operator
`loc g` from the states of its source to combinations of states of its target, and a diagram
acts through `PresentedBicategory.stateOp`.

* `PresentedBicategory.StrandModel`: labels allowed on the letters, with local operators that
  respect them.
* `PresentedBicategory.StrandModel.stateOp_mem`: diagrams send states to combinations of states.
* `PresentedBicategory.StrandModel.stateOp_eq_zero`: if the operators of the given relations
  vanish on states then those of all relations do.
-/

universe u₁ u₂ u₃ u₄ u₅

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]

/-- Labels for the strands of a presented 2-category with local operators of the generators. -/
structure StrandModel (k : Type u₄) [CommRing k] (dom cod : G → List L) (Λ : Type u₅) where
  /-- the labels allowed on a letter -/
  ok : L → Λ → Prop
  /-- the operator of a generator on a list of labels of its source -/
  loc : G → List Λ → (List Λ →₀ k)
  /-- the operators send states to combinations of states -/
  loc_mem : ∀ g t, List.Forall₂ ok (dom g) t →
    loc g t ∈ Finsupp.supported k k {t' | List.Forall₂ ok (cod g) t'}

namespace StrandModel

variable {Λ : Type u₅} {dom cod : G → List L} (M : StrandModel k dom cod Λ)

/-- The states of a word: one allowed label for every letter. -/
def states (x : List L) : Set (List Λ) := {s | List.Forall₂ M.ok x s}

/-- A state of three words side by side. -/
theorem exists_context {u x v : List L} {s : List Λ} (h : s ∈ M.states (u ++ x ++ v)) :
    ∃ pre t post, s = pre ++ t ++ post ∧ pre ∈ M.states u ∧ t ∈ M.states x ∧
      post ∈ M.states v := by
  obtain ⟨s₁, post, rfl, h₁, h₂⟩ := forall₂_append_left h
  obtain ⟨pre, t, rfl, h₃, h₄⟩ := forall₂_append_left h₁
  exact ⟨pre, t, post, rfl, h₃, h₄, h₂⟩

/-- States of three words make up a state of their concatenation. -/
theorem context_mem {u x v : List L} {pre t post : List Λ} (h₁ : pre ∈ M.states u)
    (h₂ : t ∈ M.states x) (h₃ : post ∈ M.states v) :
    pre ++ t ++ post ∈ M.states (u ++ x ++ v) :=
  List.rel_append (List.rel_append h₁ h₂) h₃

/-- A state has one label for every letter. -/
theorem length_eq {x : List L} {s : List Λ} (h : s ∈ M.states x) : s.length = x.length :=
  (List.Forall₂.length_eq h).symm

/-- The operator of one layer on a state of its source. -/
theorem labelOp_apply (g : G) {u v : List L} {pre t post : List Λ} (h₁ : pre ∈ M.states u)
    (h₃ : post ∈ M.states v) :
    labelOp M.loc u.length v.length g (Finsupp.single (pre ++ t ++ post) 1) =
      embed k pre post (M.loc g t) :=
  labelOp_single_context M.loc g (M.length_eq h₁) (M.length_eq h₃)

/-- Writing states around combinations of states gives combinations of states. -/
theorem embed_mem {u x v : List L} {pre post : List Λ} (h₁ : pre ∈ M.states u)
    (h₃ : post ∈ M.states v) {w : List Λ →₀ k}
    (hw : w ∈ Finsupp.supported k k (M.states x)) :
    embed k pre post w ∈ Finsupp.supported k k (M.states (u ++ x ++ v)) := by
  refine map_mem_of_forall_single (embed k pre post) (fun t ht => ?_) hw
  rw [embed_single]
  exact Finsupp.single_mem_supported k 1 (M.context_mem h₁ ht h₃)

variable {act : L → X → X} {reg : G → X}

/-- The operator of a combination of diagrams sends combinations of states to combinations of
states. -/
theorem stateOp_mem {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) {w : List Λ →₀ k}
    (hw : w ∈ Finsupp.supported k k (M.states x)) :
    stateOp M.loc m w ∈ Finsupp.supported k k (M.states y) := by
  induction hm using Submodule.span_induction generalizing w with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x w with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simpa using hw
    | cons l d ih =>
      obtain ⟨-, -, rfl, h4⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons, stateOp_mul, LinearMap.comp_apply]
      refine ih (map_mem_of_forall_single _ (fun s hs => ?_) hw) h4
      obtain ⟨pre, t, post, rfl, h₁, h₂, h₃⟩ := M.exists_context hs
      rw [stateOp_ι, M.labelOp_apply l.2.1 h₁ h₃]
      exact M.embed_mem h₁ h₃ (M.loc_mem _ _ h₂)
  | zero => simp
  | add m n _ _ ihm ihn =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ihm hw) (ihn hw)
  | smul c m _ ihm =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (ihm hw)

/-- The operators of two generators at disjoint places commute. -/
theorem stateOp_exch {a : X} {x y : List L} {ρ : PreCell k L G}
    (hρ : ρ ∈ exch k act reg dom cod a x y) {s : List Λ} (hs : s ∈ M.states x) :
    stateOp M.loc ρ (Finsupp.single s 1) = 0 := by
  obtain ⟨p, g, q, g', r, h1, -, rfl⟩ := hρ
  simp only [isDiag_cons_iff, isDiag_nil_iff] at h1
  obtain ⟨-, -, rfl, -⟩ := h1
  obtain ⟨P, A, rest, rfl, hP, hA, hrest⟩ := M.exists_context hs
  obtain ⟨Q, B, R, rfl, hQ, hB, hR⟩ := M.exists_context hrest
  rw [map_sub, LinearMap.sub_apply, stateOp_mul, stateOp_mul, LinearMap.comp_apply,
    LinearMap.comp_apply, stateOp_ι, stateOp_ι, stateOp_ι, stateOp_ι, sub_eq_zero]
  have e : P ++ A ++ (Q ++ B ++ R) = (P ++ A ++ Q) ++ B ++ R := by simp
  have key₁ : ∀ A' ∈ M.states (cod g),
      labelOp M.loc (p ++ cod g ++ q).length r.length g'
          (embed k P (Q ++ B ++ R) (Finsupp.single A' 1)) =
        ((embed k P R).comp ((glue k Q).flip (M.loc g' B))) (Finsupp.single A' 1) := by
    intro A' hA'
    rw [embed_single, show P ++ A' ++ (Q ++ B ++ R) = (P ++ A' ++ Q) ++ B ++ R by simp,
      M.labelOp_apply g' (M.context_mem hP hA' hQ) hR]
    simp [glue_single_left, embed_embed]
  have key₂ : ∀ B' ∈ M.states (cod g'),
      labelOp M.loc p.length (q ++ cod g' ++ r).length g
          (embed k (P ++ A ++ Q) R (Finsupp.single B' 1)) =
        (embed k P R).comp (glue k Q (M.loc g A)) (Finsupp.single B' 1) := by
    intro B' hB'
    rw [embed_single, show (P ++ A ++ Q) ++ B' ++ R = P ++ A ++ (Q ++ B' ++ R) by simp,
      M.labelOp_apply g hP (M.context_mem hQ hB' hR)]
    simp [glue_single_right, embed_embed]
  have e₁ : stateOp M.loc (FreeAlgebra.ι k (p ++ cod g ++ q, g', r))
      (embed k P (Q ++ B ++ R) (M.loc g A)) = embed k P R (glue k Q (M.loc g A) (M.loc g' B)) := by
    rw [stateOp_ι]
    refine map_eq_of_forall_single ((labelOp M.loc (p ++ cod g ++ q).length r.length g').comp
      (embed k P (Q ++ B ++ R))) ((embed k P R).comp ((glue k Q).flip (M.loc g' B)))
      (fun A' hA' => ?_) (M.loc_mem _ _ hA)
    simpa using key₁ A' hA'
  have e₂ : stateOp M.loc (FreeAlgebra.ι k (p, g, q ++ cod g' ++ r))
      (embed k (P ++ A ++ Q) R (M.loc g' B)) = embed k P R (glue k Q (M.loc g A) (M.loc g' B)) := by
    rw [stateOp_ι]
    refine map_eq_of_forall_single ((labelOp M.loc p.length (q ++ cod g' ++ r).length g).comp
      (embed k (P ++ A ++ Q) R)) ((embed k P R).comp (glue k Q (M.loc g A)))
      (fun B' hB' => ?_) (M.loc_mem _ _ hB)
    simpa using key₂ B' hB'
  rw [stateOp_ι] at e₁ e₂
  conv_lhs => rw [M.labelOp_apply g hP hrest, e₁]
  conv_rhs => rw [e, M.labelOp_apply g' (M.context_mem hP hA hQ) hR, e₂]

/-- If the operators of the given relations vanish on states, then those of all relations vanish
on combinations of states. -/
theorem stateOp_eq_zero {R : X → List L → List L → Set (PreCell k L G)}
    (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
      ∀ s ∈ M.states x, stateOp M.loc ρ (Finsupp.single s 1) = 0)
    {a : X} {x y : List L} {m : PreCell k L G} (hm : m ∈ ideal k act reg dom cod R a x y)
    {w : List Λ →₀ k} (hw : w ∈ Finsupp.supported k k (M.states x)) :
    stateOp M.loc m w = 0 := by
  induction hm using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρ, hρc, hα, -, rfl⟩ := hm
    rw [stateOp_mul, stateOp_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    suffices h0 : stateOp M.loc (whisk k u v ρ) (stateOp M.loc α w) = 0 by rw [h0, map_zero]
    refine map_eq_zero_of_forall_single _ (fun s hs => ?_) (M.stateOp_mem hα hw)
    obtain ⟨pre, t, post, rfl, hpre, ht, hpost⟩ := M.exists_context hs
    have e := LinearMap.congr_fun (stateOp_whisk_comp_embed M.loc u v (M.length_eq hpre)
      (M.length_eq hpost) ρ) (Finsupp.single t 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single] at e
    rw [e]
    have h1 : stateOp M.loc ρ (Finsupp.single t 1) = 0 := by
      rcases hρ with hρ | hρ
      · exact hR _ _ _ _ hρ hρc t ht
      · exact M.stateOp_exch hρ ht
    rw [h1, map_zero]
  | zero => simp
  | add m n _ _ ihm ihn => rw [map_add, LinearMap.add_apply, ihm, ihn, add_zero]
  | smul c m _ ihm => rw [map_smul, LinearMap.smul_apply, ihm, smul_zero]

end StrandModel

end PresentedBicategory
