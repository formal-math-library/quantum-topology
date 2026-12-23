/-
The graded trace of a state model of a graded 2-category given by generators and relations.
-/
import Canon.Lemmas.Bicategory.PresentedStateModel
import Canon.Bicategory.Presented.Graded
import Canon.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.Decategorification
import Mathlib.Data.Set.Finite.List

/-!
# The graded trace of a state model of a presented 2-category

A state model of a presented 2-category (`Canon.Lemmas.Bicategory.PresentedStateModel`) whose
local operators send states to combinations of states, satisfy the interchange law for two
generators side by side and satisfy the given relations gives an operator
`PresentedBicategory.stateMap` for every 2-morphism, compatible with vertical composition.
When the set of labels is finite, a word has finitely many states, and a 2-endomorphism has a
trace on the states of its word. If the labels have degrees and the local operators raise the
degree of a state by the degree of the generator, the trace on the states of a given degree
(`PresentedBicategory.stateTrace`) is cyclic for the homogeneous 2-morphisms.

* `PresentedBicategory.stateTrace_id`: the trace of an identity on the states of degree `j` is
  the number of these states.
* `PresentedBicategory.stateTrace_comp_comm`: the trace of `η ≫ θ` on the states of degree `j`
  is the trace of `θ ≫ η` on the states of degree `j + n`, for `η` of degree `n` and `θ` of
  degree `-n`.
* `PresentedBicategory.exists_stateTrace`: for every integer `c` there is an additive map on the
  morphisms of the split Grothendieck category of the shifted 1-morphisms that sends the class
  `[f{t}, e]` to the trace of `e` on the states of degree `c - t` of `f`.
-/

universe u₁ u₂ u₃ u₄ u₅

open CategoryTheory Bicategory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₅} {k : Type u₄} [CommRing k]

section Cutoff

variable (k) (S : Set (List Λ))

open Classical in
/-- The projection of the combinations of lists of labels onto the combinations of the lists
of a set `S`: the coefficients of the other lists are replaced by zero. -/
noncomputable def cutoff : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) :=
  (Finsupp.supported k k S).subtype ∘ₗ Finsupp.restrictDom k k S

variable {k S}

/-- The projection takes its values in the combinations of the lists of `S`. -/
theorem cutoff_mem (v : List Λ →₀ k) : cutoff k S v ∈ Finsupp.supported k k S :=
  Submodule.coe_mem _

/-- The projection fixes the combinations of the lists of `S`. -/
theorem cutoff_of_mem {v : List Λ →₀ k} (hv : v ∈ Finsupp.supported k k S) :
    cutoff k S v = v := by
  classical
  have h := LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (M := k) (R := k) S) ⟨v, hv⟩
  exact congrArg Subtype.val h

/-- A sum of diagonal coefficients of a composite of two operators between the combinations
of two finite sets of lists does not depend on the order of the composite. -/
theorem sum_apply_comp_comm {P Q : Finset (List Λ)}
    (T T' : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k))
    (hT : ∀ s ∈ P, T (Finsupp.single s 1) ∈ Finsupp.supported k k (Q : Set (List Λ)))
    (hT' : ∀ r ∈ Q, T' (Finsupp.single r 1) ∈ Finsupp.supported k k (P : Set (List Λ))) :
    ∑ s ∈ P, T' (T (Finsupp.single s 1)) s = ∑ r ∈ Q, T (T' (Finsupp.single r 1)) r := by
  have expand : ∀ (Q : Finset (List Λ)) (v : List Λ →₀ k),
      v ∈ Finsupp.supported k k (Q : Set (List Λ)) →
      ∀ (T' : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k)) (s : List Λ),
        T' v s = ∑ r ∈ Q, v r * T' (Finsupp.single r 1) s := by
    intro Q v hv T' s
    have e : v = ∑ r ∈ Q, v r • Finsupp.single r (1 : k) := by
      conv_lhs => rw [← Finsupp.sum_single v]
      rw [Finsupp.sum_of_support_subset v ((Finsupp.mem_supported k v).1 hv) _
        (fun _ _ => Finsupp.single_zero _)]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [e]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  calc ∑ s ∈ P, T' (T (Finsupp.single s 1)) s
      = ∑ s ∈ P, ∑ r ∈ Q, T (Finsupp.single s 1) r * T' (Finsupp.single r 1) s :=
        Finset.sum_congr rfl (fun s hs => expand Q _ (hT s hs) T' s)
    _ = ∑ r ∈ Q, ∑ s ∈ P, T' (Finsupp.single r 1) s * T (Finsupp.single s 1) r := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => mul_comm _ _))
    _ = ∑ r ∈ Q, T (T' (Finsupp.single r 1)) r :=
        Finset.sum_congr rfl (fun r hr => (expand P _ (hT' r hr) T r).symm)

end Cutoff

section StateMap

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L} {ok : X → Λ → Prop}
  {loc : G → List Λ → (List Λ →₀ k)} {R : X → List L → List L → Set (PreCell k L G)}

/-- The linear map on the 2-morphisms between two words induced by a linear map on the spans
of diagrams that vanishes on the relations. -/
def Hom₂.liftTo {N : Type*} [AddCommGroup N] [Module k N] {a : X} {x y : List L}
    (φ : PreCell k L G →ₗ[k] N) (hφ : ∀ m ∈ ideal k act reg dom cod R a x y, φ m = 0) :
    Hom₂ k act reg dom cod R a x y →ₗ[k] N :=
  Submodule.liftQ _ (φ.comp (cells k act reg dom cod a x y).subtype) (fun m hm => hφ m hm)

variable (hloc : ∀ g t, IsState act ok (reg g) (dom g) t →
  loc g t ∈ Finsupp.supported k k {t' | IsState act ok (reg g) (cod g) t'})
  (hexch : ∀ g g' t, reg g = wordAct act (dom g') (reg g') →
    wordAct act (dom g') (reg g') = wordAct act (cod g') (reg g') →
    IsState act ok (reg g') (dom g ++ dom g') t →
    labelOp loc (cod g).length 0 g' (labelOp loc 0 (dom g').length g (Finsupp.single t 1)) =
      labelOp loc 0 (cod g').length g (labelOp loc (dom g).length 0 g' (Finsupp.single t 1)))
  (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
    ∀ s, IsState act ok b x s → stateOp loc ρ (Finsupp.single s 1) = 0)
  {a b : PresentedBicategory k act reg dom cod R}

/-- The operator of a 2-morphism `f ⟶ g` of the 2-category presented by generators and
relations, in a state model whose local operators satisfy the relations: the class of a span
of diagrams acts on the combinations of states of `f` by its operator `stateOp`, and the lists
that are not states of `f` are sent to zero. -/
noncomputable def stateMap (f g : a ⟶ b) : (f ⟶ g) →ₗ[k] (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) :=
  Hom₂.liftTo (N := (List Λ →₀ k) →ₗ[k] (List Λ →₀ k)) (R := R) (a := a.as) (x := f.1) (y := g.1)
    ((LinearMap.lcomp k (List Λ →₀ k) (cutoff k {s | IsState act ok a.as f.1 s})).comp
      (stateOp loc))
    (fun _ hm => LinearMap.ext fun v =>
      stateOp_eq_zero_of_mem_ideal hloc hexch hR hm (cutoff_mem v))

/-- The operator of the class of a span of diagrams: the projection onto the combinations of
states, followed by the operator of the span. -/
theorem stateMap_cell {f g : a ⟶ b} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) (v : List Λ →₀ k) :
    stateMap hloc hexch hR f g (cell f g m hm) v =
      stateOp loc m (cutoff k {s | IsState act ok a.as f.1 s} v) :=
  rfl

/-- On a combination of states, the operator of the class of a span of diagrams is the operator
of the span. -/
theorem stateMap_cell_of_mem {f g : a ⟶ b} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) {v : List Λ →₀ k}
    (hv : v ∈ Finsupp.supported k k {s | IsState act ok a.as f.1 s}) :
    stateMap hloc hexch hR f g (cell f g m hm) v = stateOp loc m v := by
  rw [stateMap_cell, cutoff_of_mem hv]

/-- The operator of an identity 2-morphism is the projection onto the combinations of
states. -/
theorem stateMap_id (f : a ⟶ b) (v : List Λ →₀ k) :
    stateMap hloc hexch hR f f (𝟙 f) v = cutoff k {s | IsState act ok a.as f.1 s} v := by
  rw [id_eq_cell, stateMap_cell, stateOp_one]
  rfl

/-- The operator of a vertical composite: the first 2-morphism acts first. -/
theorem stateMap_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) (v : List Λ →₀ k) :
    stateMap hloc hexch hR f h (η ≫ θ) v =
      stateMap hloc hexch hR g h θ (stateMap hloc hexch hR f g η v) := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  obtain ⟨n, hn, rfl⟩ := exists_cell θ
  rw [cell_comp_cell, stateMap_cell, stateMap_cell hloc hexch hR hm,
    stateMap_cell hloc hexch hR hn, stateOp_mul, LinearMap.comp_apply,
    cutoff_of_mem (stateOp_mem_states hloc hm (cutoff_mem v))]

end StateMap

section Degree

variable (ldeg : Λ → ℤ)

/-- The degree of a list of labels: the sum of the degrees of its labels. -/
def labelsDeg (s : List Λ) : ℤ := (s.map ldeg).sum

/-- The degree of a concatenation of lists of labels is the sum of the degrees. -/
theorem labelsDeg_append (s t : List Λ) :
    labelsDeg ldeg (s ++ t) = labelsDeg ldeg s + labelsDeg ldeg t := by
  simp [labelsDeg]

variable {ldeg}
variable {act : L → X → X} {reg : G → X} {dom cod : G → List L} {ok : X → Λ → Prop}
  {loc : G → List Λ → (List Λ →₀ k)} {gdeg : G → ℤ}

variable (hloc : ∀ g t, IsState act ok (reg g) (dom g) t →
  loc g t ∈ Finsupp.supported k k {t' | IsState act ok (reg g) (cod g) t'})
  (hdeg : ∀ g t, IsState act ok (reg g) (dom g) t →
    loc g t ∈ Finsupp.supported k k {t' | labelsDeg ldeg t' = labelsDeg ldeg t + gdeg g})
include hloc hdeg

/-- The operator of a layer of a diagram raises the degree of a state by the degree of its
generator. -/
theorem labelOp_mem_states_deg {a : X} {l : Layer L G}
    (h1 : reg l.2.1 = wordAct act l.2.2 a)
    (h2 : wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1))
    {s : List Λ} (hs : IsState act ok a (l.1 ++ dom l.2.1 ++ l.2.2) s) :
    labelOp loc l.1.length l.2.2.length l.2.1 (Finsupp.single s 1) ∈
      Finsupp.supported k k {t | IsState act ok a (l.1 ++ cod l.2.1 ++ l.2.2) t ∧
        labelsDeg ldeg t = labelsDeg ldeg s + gdeg l.2.1} := by
  have hst := labelOp_mem_states hloc h1 h2 hs
  obtain ⟨pre, t, post, rfl, hpre, hpost, hU, ht, hV⟩ := hs.exists_context
  have e : {t' | IsState act ok a (l.1 ++ cod l.2.1 ++ l.2.2) t' ∧
      labelsDeg ldeg t' = labelsDeg ldeg (pre ++ t ++ post) + gdeg l.2.1} =
      {t' | IsState act ok a (l.1 ++ cod l.2.1 ++ l.2.2) t'} ∩
        {t' | labelsDeg ldeg t' = labelsDeg ldeg (pre ++ t ++ post) + gdeg l.2.1} := rfl
  rw [e, Finsupp.supported_inter]
  refine ⟨hst, ?_⟩
  rw [labelOp_single_context loc _ hpre hpost]
  rw [← h1] at ht
  refine map_mem_of_forall_single (embed k pre post) (fun t' ht' => ?_) (hdeg _ _ ht)
  rw [embed_single]
  refine Finsupp.single_mem_supported k 1 ?_
  have ht'' : labelsDeg ldeg t' = labelsDeg ldeg t + gdeg l.2.1 := ht'
  show labelsDeg ldeg (pre ++ t' ++ post) = labelsDeg ldeg (pre ++ t ++ post) + gdeg l.2.1
  rw [labelsDeg_append, labelsDeg_append, labelsDeg_append, labelsDeg_append, ht'']
  ring

/-- The operator of a diagram raises the degree of a combination of states by the degree of
the diagram. -/
theorem stateOp_prod_mem_states_deg {a : X} {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) {j : ℤ} {v : List Λ →₀ k}
    (hv : v ∈ Finsupp.supported k k {s | IsState act ok a x s ∧ labelsDeg ldeg s = j}) :
    stateOp loc (d.map (FreeAlgebra.ι k)).prod v ∈
      Finsupp.supported k k {s | IsState act ok a y s ∧
        labelsDeg ldeg s = j + layersDeg gdeg d} := by
  induction d generalizing x j v with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    simpa using hv
  | cons l d ih =>
    obtain ⟨h1, h2, rfl, h4⟩ := isDiag_cons_iff.1 hd
    rw [List.map_cons, List.prod_cons, stateOp_mul, LinearMap.comp_apply, layersDeg_cons,
      ← add_assoc]
    refine ih h4 (map_mem_of_forall_single _ (fun s hs => ?_) hv)
    obtain ⟨hs1, rfl⟩ := hs
    rw [stateOp_ι]
    exact labelOp_mem_states_deg hloc hdeg h1 h2 hs1

/-- The operator of a homogeneous span of diagrams raises the degree of a combination of
states by its degree. -/
theorem stateOp_mem_states_deg {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) {n : ℤ}
    (hmn : m ∈ PreCell.homogeneousPart k gdeg n) {j : ℤ} {v : List Λ →₀ k}
    (hv : v ∈ Finsupp.supported k k {s | IsState act ok a x s ∧ labelsDeg ldeg s = j}) :
    stateOp loc m v ∈
      Finsupp.supported k k {s | IsState act ok a y s ∧ labelsDeg ldeg s = j + n} := by
  have key : ∀ m ∈ cells k act reg dom cod a x y, stateOp loc (proj k gdeg n m) v ∈
      Finsupp.supported k k {s | IsState act ok a y s ∧ labelsDeg ldeg s = j + n} := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨d, hd, rfl⟩ := hm
      rw [proj_of_mem (prod_mem_homogeneousPart d)]
      split_ifs with h
      · subst h
        exact stateOp_prod_mem_states_deg hloc hdeg hd hv
      · rw [map_zero, LinearMap.zero_apply]
        exact zero_mem _
    | zero =>
      rw [map_zero, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    | add m m' _ _ ih ih' =>
      rw [map_add, map_add, LinearMap.add_apply]
      exact add_mem ih ih'
    | smul c m _ ih =>
      rw [map_smul, map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ ih
  have h := key m hm
  rwa [proj_of_mem hmn, if_pos rfl] at h

end Degree

section Trace

variable [Finite Λ] (act : L → X → X) (ok : X → Λ → Prop) (ldeg : Λ → ℤ)

/-- The finite set of the states of degree `j` of the word `x` with base object `a`. -/
noncomputable def statesOfDeg (a : X) (x : List L) (j : ℤ) : Finset (List Λ) :=
  (Set.Finite.subset (List.finite_length_eq Λ (x.length + 1))
    (fun _ hs => hs.1.length_eq) :
      {s : List Λ | IsState act ok a x s ∧ labelsDeg ldeg s = j}.Finite).toFinset

variable {act ok ldeg}

/-- The members of `statesOfDeg` are the states of the given degree. -/
@[simp]
theorem mem_statesOfDeg {a : X} {x : List L} {j : ℤ} {s : List Λ} :
    s ∈ statesOfDeg act ok ldeg a x j ↔ IsState act ok a x s ∧ labelsDeg ldeg s = j :=
  Set.Finite.mem_toFinset _

/-- The finite set `statesOfDeg`, as a set, is the set of the states of the given degree. -/
theorem coe_statesOfDeg (a : X) (x : List L) (j : ℤ) :
    (statesOfDeg act ok ldeg a x j : Set (List Λ)) =
      {s | IsState act ok a x s ∧ labelsDeg ldeg s = j} :=
  Set.Finite.coe_toFinset _

variable {reg : G → X} {dom cod : G → List L}
  {loc : G → List Λ → (List Λ →₀ k)} {R : X → List L → List L → Set (PreCell k L G)}
  {gdeg : G → ℤ}

variable (hloc : ∀ g t, IsState act ok (reg g) (dom g) t →
  loc g t ∈ Finsupp.supported k k {t' | IsState act ok (reg g) (cod g) t'})
  (hexch : ∀ g g' t, reg g = wordAct act (dom g') (reg g') →
    wordAct act (dom g') (reg g') = wordAct act (cod g') (reg g') →
    IsState act ok (reg g') (dom g ++ dom g') t →
    labelOp loc (cod g).length 0 g' (labelOp loc 0 (dom g').length g (Finsupp.single t 1)) =
      labelOp loc 0 (cod g').length g (labelOp loc (dom g).length 0 g' (Finsupp.single t 1)))
  (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
    ∀ s, IsState act ok b x s → stateOp loc ρ (Finsupp.single s 1) = 0)
  (hdeg : ∀ g t, IsState act ok (reg g) (dom g) t →
    loc g t ∈ Finsupp.supported k k {t' | labelsDeg ldeg t' = labelsDeg ldeg t + gdeg g})
  (hhom : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
  {a b : PresentedBicategory k act reg dom cod R}

variable (ldeg) in
/-- The trace of a 2-endomorphism of `f` on the states of degree `j` of `f`: the sum of the
diagonal coefficients of its operator. -/
noncomputable def stateTrace (f : a ⟶ b) (j : ℤ) : (f ⟶ f) →ₗ[k] k :=
  ∑ s ∈ statesOfDeg act ok ldeg a.as f.1 j,
    (Finsupp.lapply s).comp ((stateMap hloc hexch hR f f).flip (Finsupp.single s 1))

/-- The trace of a 2-endomorphism on the states of degree `j` is the sum of the diagonal
coefficients of its operator. -/
theorem stateTrace_apply (f : a ⟶ b) (j : ℤ) (e : f ⟶ f) :
    stateTrace ldeg hloc hexch hR f j e =
      ∑ s ∈ statesOfDeg act ok ldeg a.as f.1 j,
        stateMap hloc hexch hR f f e (Finsupp.single s 1) s := by
  simp [stateTrace, LinearMap.sum_apply]

/-- The trace of the identity of `f` on the states of degree `j` is the number of these
states. -/
theorem stateTrace_id (f : a ⟶ b) (j : ℤ) :
    stateTrace ldeg hloc hexch hR f j (𝟙 f) = ((statesOfDeg act ok ldeg a.as f.1 j).card : k) := by
  rw [stateTrace_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  rw [stateMap_id, cutoff_of_mem (S := {s | IsState act ok a.as f.1 s})
    (Finsupp.single_mem_supported k 1 (mem_statesOfDeg.1 hs).1), Finsupp.single_eq_same,
    Nat.cast_one]

omit [Finite Λ] in
include hdeg in
/-- The operator of a homogeneous 2-morphism raises the degree of a combination of states by
its degree. -/
theorem stateMap_mem_deg {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g}
    (hη : η ∈ (grading gdeg hhom).deg f g n) {j : ℤ} {v : List Λ →₀ k}
    (hv : v ∈ Finsupp.supported k k {s | IsState act ok a.as f.1 s ∧ labelsDeg ldeg s = j}) :
    stateMap hloc hexch hR f g η v ∈
      Finsupp.supported k k {s | IsState act ok a.as g.1 s ∧ labelsDeg ldeg s = j + n} := by
  obtain ⟨m, hm, hmn, rfl⟩ := (mem_grading_deg_iff gdeg hhom).1 hη
  have hv' : v ∈ Finsupp.supported k k {s | IsState act ok a.as f.1 s} :=
    Finsupp.supported_mono (fun s hs => hs.1) hv
  have h := stateMap_cell_of_mem hloc hexch hR hm hv'
  rw [cell] at h
  rw [h]
  exact stateOp_mem_states_deg hloc hdeg hm hmn hv

include hdeg in
/-- The traces on the states of a given degree are cyclic for homogeneous 2-morphisms: the
trace of `η ≫ θ` on the states of degree `j` of `f` is the trace of `θ ≫ η` on the states of
degree `j + n` of `g`, when `η` has degree `n` and `θ` has degree `-n`. -/
theorem stateTrace_comp_comm {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g} {θ : g ⟶ f}
    (hη : η ∈ (grading gdeg hhom).deg f g n) (hθ : θ ∈ (grading gdeg hhom).deg g f (-n))
    (j : ℤ) :
    stateTrace ldeg hloc hexch hR f j (η ≫ θ) =
      stateTrace ldeg hloc hexch hR g (j + n) (θ ≫ η) := by
  rw [stateTrace_apply, stateTrace_apply]
  simp only [stateMap_comp]
  refine sum_apply_comp_comm (stateMap hloc hexch hR f g η) (stateMap hloc hexch hR g f θ)
    (fun s hs => ?_) (fun r hr => ?_)
  · rw [coe_statesOfDeg]
    exact stateMap_mem_deg hloc hexch hR hdeg hhom hη
      (Finsupp.single_mem_supported k 1 (mem_statesOfDeg.1 hs))
  · rw [coe_statesOfDeg]
    have h := stateMap_mem_deg hloc hexch hR hdeg hhom hθ
      (Finsupp.single_mem_supported k 1 (mem_statesOfDeg.1 hr))
    rwa [add_neg_cancel_right] at h

include hdeg in
/-- The graded trace of a state model of a graded 2-category presented by generators and
relations. Suppose that the local operators `loc` send states to combinations of states
(`hloc`), satisfy the interchange law (`hexch`) and the relations (`hR`), and raise the degree
`labelsDeg ldeg` of a state by the degree of the generator (`hdeg`). Then for every integer `c`
there is an additive map on the morphisms from `a` to `b` of the split Grothendieck category of
the shifted 1-morphisms that sends the class `[f{t}, e]` to the trace of `e` on the states of
degree `c - t` of `f`. -/
theorem exists_stateTrace (a b : X) (c : ℤ) :
    letI := grading gdeg hhom
    ∃ χ : ((SplitGrothendieck.mk (Shifted.mk (mk a : PresentedBicategory k act reg dom cod R)) :
          SplitGrothendieck (Shifted (PresentedBicategory k act reg dom cod R))) ⟶
        SplitGrothendieck.mk (Shifted.mk (mk b))) →+ k,
      ∀ (f : (mk a : PresentedBicategory k act reg dom cod R) ⟶ mk b) (t : ℤ) (e : f ⟶ f)
        (he : e ≫ e = e) (hdeg0 : e ∈ Grading.deg f f 0),
        χ (SplitGrothendieck.classOfShiftedIdem f t e he hdeg0) =
          stateTrace ldeg hloc hexch hR f (c - t) e := by
  let _ := grading gdeg hhom
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace
    (B := Shifted (PresentedBicategory k act reg dom cod R))
    (a := Shifted.mk (mk a)) (b := Shifted.mk (mk b))
    (fun F : Shifted.Hom (Shifted.mk (mk a : PresentedBicategory k act reg dom cod R))
        (Shifted.mk (mk b)) =>
      ((stateTrace ldeg hloc hexch hR F.hom (c - F.shift)).toAddMonoidHom).comp
        (AddSubgroup.subtype _))
    (fun {F F'} η θ => by
      show stateTrace ldeg hloc hexch hR F.hom (c - F.shift) (η.1 ≫ θ.1) =
        stateTrace ldeg hloc hexch hR F'.hom (c - F'.shift) (θ.1 ≫ η.1)
      have hθ : θ.1 ∈ (grading gdeg hhom).deg F'.hom F.hom (-(F.shift - F'.shift)) := by
        rw [neg_sub]
        exact θ.2
      rw [stateTrace_comp_comm hloc hexch hR hdeg hhom η.2 hθ (c - F.shift)]
      congr 2
      ring)
  exact ⟨χ, fun f t e he hdeg0 => hχ _ _ _⟩

end Trace

end PresentedBicategory
