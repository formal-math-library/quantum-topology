/-
Path models of 2-categories given by generators and relations.
-/
import Canon.Lemmas.Bicategory.PresentedStateModel

/-!
# Path models of presented 2-categories

A path model of a presented 2-category `PresentedBicategory k act reg dom cod R` is a
representation on free modules over a `k`-algebra `K` in which the labels of two neighbouring
regions of a word constrain each other. Every letter `l` has a relation `step l c d` between
the label `c` of the region on its left and the label `d` of the region on its right, and
every object `a` has a set of labels, the labels `c` with `ok a c`. A chain of a word is a
list of labels, one for every region from left to right, in which the labels on the two sides
of every letter are related (`PresentedBicategory.IsChain`); it is a path of the word with
base object `a` when its last label is allowed at `a` (`PresentedBicategory.IsPath`). A
generating 2-morphism `g` has a local operator `loc g`, which sends a path of its source to a
combination of chains of its target with the same first and last label. As in a state model
(`Canon.Lemmas.Bicategory.PresentedStateModel`), a layer acts on the labels of its generator,
and this extends to an algebra map from the free algebra on the layers
(`PresentedBicategory.pathHom`, `PresentedBicategory.pathOp`).

* `PresentedBicategory.pathOp_mem_paths`: the operator of a span of diagrams sends combinations
  of paths to combinations of paths.
* `PresentedBicategory.pathOp_exch`: the interchange law holds on the paths, because a local
  operator keeps the first and the last label.
* `PresentedBicategory.pathOp_eq_zero_of_mem_ideal`: if the operators of the given relations
  vanish on the paths, then the operator of every relation between two words vanishes on the
  combinations of paths of its source.
* `PresentedBicategory.smul_one_notMem_ideal_of_isPath`: no multiple of the empty diagram of a
  word with a path, by a scalar with non-zero image in `K`, is a relation; so the identity
  2-morphism of such a word is not killed by this scalar.
-/

universe u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₅} {k : Type u₄} [CommRing k]
  {K : Type u₆} [CommRing K]

section Chains

variable (step : L → Λ → Λ → Prop)

/-- A chain of the word `w`: a list of labels, one for every region of the word from left to
right, such that the label `c` on the left and the label `d` on the right of every letter `l`
satisfy `step l c d`. -/
def IsChain : List L → List Λ → Prop
  | [], s => ∃ c, s = [c]
  | l :: w, s => ∃ c d s', s = c :: d :: s' ∧ step l c d ∧ IsChain w (d :: s')

variable {step}

/-- A chain of a word has one label more than the word has letters. -/
theorem IsChain.length_eq {w : List L} {s : List Λ} (h : IsChain step w s) :
    s.length = w.length + 1 := by
  induction w generalizing s with
  | nil =>
    obtain ⟨c, rfl⟩ := h
    rfl
  | cons l w ih =>
    obtain ⟨c, d, s', rfl, -, h'⟩ := h
    simp [ih h']

/-- A chain of a word starts with a label. -/
theorem IsChain.exists_cons {w : List L} {s : List Λ} (h : IsChain step w s) :
    ∃ c t, s = c :: t := by
  cases w with
  | nil =>
    obtain ⟨c, rfl⟩ := h
    exact ⟨c, [], rfl⟩
  | cons l w =>
    obtain ⟨c, d, s', rfl, -, -⟩ := h
    exact ⟨c, d :: s', rfl⟩

/-- A chain of a word ends with a label. -/
theorem IsChain.exists_concat {w : List L} {s : List Λ} (h : IsChain step w s) :
    ∃ A c, s = A ++ [c] := by
  obtain ⟨c, t, rfl⟩ := h.exists_cons
  exact ⟨(c :: t).dropLast, (c :: t).getLast (by simp),
    (List.dropLast_append_getLast (by simp)).symm⟩

/-- A chain of `u ++ w` is a chain of `u` and a chain of `w` that share the label of the region
between the two words. -/
theorem isChain_append_iff {u w : List L} {s : List Λ} :
    IsChain step (u ++ w) s ↔
      ∃ A c B, s = A ++ c :: B ∧ IsChain step u (A ++ [c]) ∧ IsChain step w (c :: B) := by
  induction u generalizing s with
  | nil =>
    constructor
    · intro h
      obtain ⟨c, B, rfl⟩ := IsChain.exists_cons h
      exact ⟨[], c, B, rfl, ⟨c, rfl⟩, h⟩
    · rintro ⟨A, c, B, rfl, ⟨c', hc'⟩, h⟩
      have hA : A = [] := by
        have := congrArg List.length hc'
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        exact List.length_eq_zero_iff.1 (by omega)
      subst hA
      exact h
  | cons l u ih =>
    rw [List.cons_append]
    constructor
    · rintro ⟨c₀, d, s', rfl, h₁, h₂⟩
      obtain ⟨A, c, B, e, hA, hB⟩ := ih.1 h₂
      refine ⟨c₀ :: A, c, B, by rw [e]; rfl, ?_, hB⟩
      cases A with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨c₀, d, [], rfl, h₁, hA⟩
      | cons d' A' =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨c₀, d, A' ++ [c], rfl, h₁, hA⟩
    · rintro ⟨A, c, B, rfl, hA, hB⟩
      obtain ⟨c₀, d, s', e, h₁, h₂⟩ := hA
      cases A with
      | nil =>
        have := congrArg List.length e
        simp at this
      | cons c₁ A' =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, e⟩ := e
        cases A' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨c₁, c, B, rfl, h₁, ih.2 ⟨[], c, B, rfl, h₂, hB⟩⟩
        | cons d' A'' =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨c₁, d', A'' ++ c :: B, rfl, h₁, ih.2 ⟨d' :: A'', c, B, rfl, h₂, hB⟩⟩

/-- A chain of `u ++ x ++ v` is made of labels for the regions of `u`, a chain of `x`, and
labels for the regions of `v`; the chain of `x` can be replaced by any chain of a word `y`
with the same first and last label. -/
theorem IsChain.exists_context {u x v : List L} {s : List Λ}
    (h : IsChain step (u ++ x ++ v) s) :
    ∃ pre m post d, s = pre ++ m ++ post ∧ pre.length = u.length ∧ post.length = v.length ∧
      IsChain step x m ∧ m.getLast? = some d ∧ IsChain step v (d :: post) ∧
      ∀ y m', IsChain step y m' → m'.head? = m.head? → m'.getLast? = m.getLast? →
        IsChain step (u ++ y ++ v) (pre ++ m' ++ post) := by
  rw [List.append_assoc] at h
  obtain ⟨A, c, B, rfl, hA, hB⟩ := isChain_append_iff.1 h
  obtain ⟨A₂, d, B₂, e, hA₂, hB₂⟩ := isChain_append_iff.1 hB
  have hh : (A₂ ++ [d]).head? = some c := by
    cases A₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      simp [e.1]
    | cons c' A₂' =>
      simp only [List.cons_append, List.cons.injEq] at e
      simp [e.1]
  refine ⟨A, A₂ ++ [d], B₂, d, ?_, ?_, ?_, hA₂, by simp, hB₂, ?_⟩
  · rw [e]
    simp
  · have := hA.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  · have := hB₂.length_eq
    simp only [List.length_cons] at this
    omega
  · intro y m' hm' h₁ h₂
    rw [hh] at h₁
    rw [List.getLast?_concat] at h₂
    obtain ⟨A₃, d', rfl⟩ := hm'.exists_concat
    rw [List.getLast?_concat, Option.some.injEq] at h₂
    subst h₂
    obtain ⟨c', t, e'⟩ : ∃ c' t, A₃ ++ d' :: B₂ = c' :: t := by
      cases A₃ with
      | nil => exact ⟨d', B₂, rfl⟩
      | cons c' A₃' => exact ⟨c', A₃' ++ d' :: B₂, rfl⟩
    have hc' : c' = c := by
      cases A₃ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e'
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h₁
        rw [← e'.1, h₁]
      | cons c'' A₃' =>
        simp only [List.cons_append, List.cons.injEq] at e'
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h₁
        rw [← e'.1, h₁]
    subst hc'
    rw [List.append_assoc u y v]
    have e'' : A ++ (A₃ ++ [d']) ++ B₂ = A ++ c' :: t := by
      rw [← e']
      simp
    rw [e'']
    refine isChain_append_iff.2 ⟨A, c', t, rfl, hA, ?_⟩
    rw [← e']
    exact isChain_append_iff.2 ⟨A₃, d', B₂, rfl, hm', hB₂⟩

end Chains

section Paths

variable (ok : X → Λ → Prop) (step : L → Λ → Λ → Prop)

/-- A path of the word `w` with base object `a`: a chain of `w` whose last label, the label of
the region of the base object, is allowed by `ok` at `a`. -/
def IsPath (a : X) (w : List L) (s : List Λ) : Prop :=
  IsChain step w s ∧ ∃ c, s.getLast? = some c ∧ ok a c

variable {ok step}

variable {act : L → X → X}

/-- If the letters carry allowed labels to allowed labels, then the first label of a path of a
word is allowed at the target of the word. -/
theorem IsChain.ok_head (hstep : ∀ l a c d, step l c d → ok a d → ok (act l a) c) {a : X}
    {w : List L} {c : Λ} {t : List Λ} (h : IsChain step w (c :: t)) {e : Λ}
    (he : (c :: t).getLast? = some e) (hok : ok a e) : ok (wordAct act w a) c := by
  induction w generalizing c t with
  | nil =>
    obtain ⟨c', hc'⟩ := h
    simp only [List.cons.injEq] at hc'
    obtain ⟨rfl, rfl⟩ := hc'
    simp only [List.getLast?_singleton, Option.some.injEq] at he
    subst he
    exact hok
  | cons l w ih =>
    obtain ⟨c', d, s', e', h₁, h₂⟩ := h
    simp only [List.cons.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rw [wordAct_cons]
    exact hstep l _ c d h₁ (ih h₂ (by simpa using he))

/-- A path of `u ++ x ++ v` is made of labels for the regions of `u`, a path of `x` over the
target of `v`, and labels for the regions of `v`; the path of `x` can be replaced by any chain
of a word `y` with the same first and last label. -/
theorem IsPath.exists_context (hstep : ∀ l a c d, step l c d → ok a d → ok (act l a) c) {a : X}
    {u x v : List L} {s : List Λ} (h : IsPath ok step a (u ++ x ++ v) s) :
    ∃ pre m post, s = pre ++ m ++ post ∧ pre.length = u.length ∧ post.length = v.length ∧
      IsPath ok step (wordAct act v a) x m ∧
      ∀ y m', IsChain step y m' → m'.head? = m.head? → m'.getLast? = m.getLast? →
        IsPath ok step a (u ++ y ++ v) (pre ++ m' ++ post) := by
  obtain ⟨hs, e, he, hok⟩ := h
  obtain ⟨pre, m, post, d, rfl, hpre, hpost, hm, hd, hv, hrep⟩ := hs.exists_context
  have key : ∀ m' : List Λ, m'.getLast? = some d →
      (pre ++ m' ++ post).getLast? = (d :: post).getLast? := by
    intro m' hm'
    obtain ⟨A, rfl⟩ : ∃ A, m' = A ++ [d] := by
      rcases List.eq_nil_or_concat m' with rfl | ⟨A, c, rfl⟩
      · simp at hm'
      · rw [List.concat_eq_append, List.getLast?_concat, Option.some.injEq] at hm'
        exact ⟨A, by rw [hm', List.concat_eq_append]⟩
    have e' : pre ++ (A ++ [d]) ++ post = (pre ++ A) ++ d :: post := by simp
    rw [e', List.getLast?_append_of_ne_nil _ (by simp)]
  refine ⟨pre, m, post, rfl, hpre, hpost, ⟨hm, d, hd, ?_⟩, ?_⟩
  · rw [key m hd] at he
    exact hv.ok_head hstep he hok
  · intro y m' hm' h₁ h₂
    refine ⟨hrep y m' hm' h₁ h₂, e, ?_, hok⟩
    rw [key m' (h₂.trans hd), ← key m hd]
    exact he

end Paths

section PathHom

variable [Algebra k K] (loc : G → List Λ → (List Λ →₀ K))

variable (k) in
/-- The algebra map from the free algebra on the layers over `k` to the opposite of the algebra
of operators on combinations of lists of labels with coefficients in a `k`-algebra `K`: the
layer `(u, g, v)` goes to the operator of `g` on the labels between the first `u.length` and
the last `v.length` ones. -/
noncomputable def pathHom : PreCell k L G →ₐ[k] (Module.End K (List Λ →₀ K))ᵐᵒᵖ :=
  FreeAlgebra.lift k fun l => MulOpposite.op (labelOp loc l.1.length l.2.2.length l.2.1)

variable (k) in
/-- The operator of a span of diagrams over `k` on combinations of lists of labels with
coefficients in a `k`-algebra `K`. -/
noncomputable def pathOp : PreCell k L G →ₗ[k] Module.End K (List Λ →₀ K) :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (pathHom k loc).toLinearMap

/-- The operator of a layer is the operator of its generator between the labels of its two words. -/
@[simp]
theorem pathOp_ι (l : Layer L G) :
    pathOp k loc (FreeAlgebra.ι k l) = labelOp loc l.1.length l.2.2.length l.2.1 := by
  simp [pathOp, pathHom]

/-- The operator of the empty diagram is the identity. -/
@[simp]
theorem pathOp_one : pathOp k loc (1 : PreCell k L G) = LinearMap.id := by
  simp [pathOp]
  rfl

/-- The operator of a product of spans of diagrams: the first factor acts first. -/
theorem pathOp_mul (m n : PreCell k L G) :
    pathOp k loc (m * n) = pathOp k loc n ∘ₗ pathOp k loc m := by
  simp [pathOp]
  rfl

/-- The operator of a scalar multiple of the empty diagram is the multiplication by the scalar. -/
theorem pathOp_algebraMap (r : k) :
    pathOp k loc (algebraMap k (PreCell k L G) r) = r • LinearMap.id := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, pathOp_one]

/-- Writing words around a span of diagrams and labels around a list: the operator of the
whiskered span acts on the middle part of the list. -/
theorem pathOp_whisk_comp_embed (u v : List L) {pre post : List Λ}
    (hpre : pre.length = u.length) (hpost : post.length = v.length) (m : PreCell k L G) :
    pathOp k loc (whisk k u v m) ∘ₗ embed K pre post = embed K pre post ∘ₗ pathOp k loc m := by
  induction m using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, pathOp_algebraMap]
    ext
    simp
  | grade1 l =>
    rw [whisk_ι, pathOp_ι, pathOp_ι]
    simp only [List.length_append]
    exact labelOp_comp_embed loc l.2.1 hpre hpost _ _
  | mul m n hm hn =>
    rw [map_mul, pathOp_mul, pathOp_mul, LinearMap.comp_assoc, hm, ← LinearMap.comp_assoc, hn,
      LinearMap.comp_assoc]
  | add m n hm hn =>
    rw [map_add, map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hm, hn]

/-- The operator of a power of a span of diagrams. -/
theorem pathOp_pow (m : PreCell k L G) (n : ℕ) : pathOp k loc (m ^ n) = pathOp k loc m ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pathOp_one, Module.End.one_eq_id]
  | succ n ih => rw [pow_succ, pathOp_mul, ih, pow_succ', Module.End.mul_eq_comp]

omit [CommRing k] [Algebra k K] in
/-- The operator of a generator on a list that is given as `p` labels, a middle part on which
the local operator is known, and `q` labels. -/
theorem labelOp_single_of_eq (g : G) {p q : ℕ} {s pre m post : List Λ} {v : List Λ →₀ K}
    (hs : s = pre ++ m ++ post) (hp : pre.length = p) (hq : post.length = q) (hv : loc g m = v) :
    labelOp loc p q g (Finsupp.single s 1) = embed K pre post v := by
  subst hs hv
  exact labelOp_single_context loc g hp hq

omit [CommRing k] [Algebra k K] in
/-- The operator of a generator on all the labels of a list is the local operator. -/
theorem labelOp_zero_zero (g : G) (s : List Λ) :
    labelOp loc 0 0 g (Finsupp.single s 1) = loc g s := by
  have h := labelOp_single_context loc g (pre := []) (t := s) (post := []) rfl rfl
  have e : embed K ([] : List Λ) [] = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro u c
    simp
  rw [e, LinearMap.id_apply] at h
  simpa using h

end PathHom

section Cells

variable [Algebra k K] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {ok : X → Λ → Prop} {step : L → Λ → Λ → Prop} {loc : G → List Λ → (List Λ →₀ K)}

variable (hstep : ∀ l a c d, step l c d → ok a d → ok (act l a) c)
  (hloc : ∀ g t, IsPath ok step (reg g) (dom g) t →
    loc g t ∈ Finsupp.supported K K
      {t' | IsChain step (cod g) t' ∧ t'.head? = t.head? ∧ t'.getLast? = t.getLast?})
include hstep hloc

omit [CommRing k] [Algebra k K] in
/-- The operator of a layer of a diagram sends a path of the word at which the layer starts to
a combination of paths of the word at which it ends. -/
theorem labelOp_mem_paths {a : X} {l : Layer L G} (h1 : reg l.2.1 = wordAct act l.2.2 a)
    {s : List Λ} (hs : IsPath ok step a (l.1 ++ dom l.2.1 ++ l.2.2) s) :
    labelOp loc l.1.length l.2.2.length l.2.1 (Finsupp.single s 1) ∈
      Finsupp.supported K K {t | IsPath ok step a (l.1 ++ cod l.2.1 ++ l.2.2) t} := by
  obtain ⟨pre, m, post, rfl, hpre, hpost, hm, hrep⟩ := hs.exists_context hstep
  rw [labelOp_single_context loc _ hpre hpost]
  rw [← h1] at hm
  refine map_mem_of_forall_single (embed K pre post) (fun t' ht' => ?_) (hloc _ _ hm)
  rw [embed_single]
  exact Finsupp.single_mem_supported K 1 (hrep _ t' ht'.1 ht'.2.1 ht'.2.2)

/-- The operator of a span of diagrams from `x` to `y` sends combinations of paths of `x` to
combinations of paths of `y`. -/
theorem pathOp_mem_paths {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) {v : List Λ →₀ K}
    (hv : v ∈ Finsupp.supported K K {s | IsPath ok step a x s}) :
    pathOp k loc m v ∈ Finsupp.supported K K {s | IsPath ok step a y s} := by
  induction hm using Submodule.span_induction generalizing v with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x v with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simpa using hv
    | cons l d ih =>
      obtain ⟨h1, h2, rfl, h4⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons, pathOp_mul, LinearMap.comp_apply]
      refine ih (map_mem_of_forall_single _ (fun s hs => ?_) hv) h4
      rw [pathOp_ι]
      exact labelOp_mem_paths hstep hloc h1 hs
  | zero => simp
  | add m n _ _ ihm ihn =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ihm hv) (ihn hv)
  | smul c m _ ihm =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_of_tower_mem _ _ (ihm hv)

end Cells

section Splice

variable (K) in
/-- The bilinear map that writes the labels `B` and then a second list after a first list
without its last label. -/
noncomputable def splice (B : List Λ) :
    (List Λ →₀ K) →ₗ[K] (List Λ →₀ K) →ₗ[K] (List Λ →₀ K) :=
  Finsupp.lift ((List Λ →₀ K) →ₗ[K] (List Λ →₀ K)) K (List Λ) fun u =>
    embed K (u.dropLast ++ B) []

/-- Splicing a single list on the left writes it without its last label, followed by the labels
`B`, before every list. -/
theorem splice_single_left (B u : List Λ) (v : List Λ →₀ K) :
    splice K B (Finsupp.single u 1) v = embed K (u.dropLast ++ B) [] v := by
  simp [splice]

/-- Splicing a single list that starts with `d` on the right of lists that end with `c`, when
the labels `B` followed by `d` start with `c`: the other labels are written after every list. -/
theorem splice_single_right {B B₀ : List Λ} {c d : Λ} (hB : B ++ [d] = c :: B₀) (W : List Λ)
    {v : List Λ →₀ K} (hv : v ∈ Finsupp.supported K K {u : List Λ | u.getLast? = some c}) :
    splice K B v (Finsupp.single (d :: W) 1) = embed K [] (B₀ ++ W) v := by
  refine map_eq_of_forall_single ((splice K B).flip (Finsupp.single (d :: W) 1))
    (embed K [] (B₀ ++ W)) (fun u hu => ?_) hv
  obtain ⟨A, rfl⟩ : ∃ A, u = A ++ [c] := by
    rcases List.eq_nil_or_concat u with rfl | ⟨A, c', rfl⟩
    · simp at hu
    · have hu' : (A.concat c').getLast? = some c := hu
      rw [List.concat_eq_append, List.getLast?_concat, Option.some.injEq] at hu'
      exact ⟨A, by rw [hu', List.concat_eq_append]⟩
  rw [LinearMap.flip_apply, splice_single_left, embed_single, embed_single]
  congr 1
  have e : B ++ d :: W = c :: (B₀ ++ W) := by
    rw [← List.cons_append, ← hB]
    simp
  simp [e]

end Splice

section Exchange

variable [Algebra k K] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {ok : X → Λ → Prop} {step : L → Λ → Λ → Prop} {loc : G → List Λ → (List Λ →₀ K)}

variable (hstep : ∀ l a c d, step l c d → ok a d → ok (act l a) c)
  (hloc : ∀ g t, IsPath ok step (reg g) (dom g) t →
    loc g t ∈ Finsupp.supported K K
      {t' | IsChain step (cod g) t' ∧ t'.head? = t.head? ∧ t'.getLast? = t.getLast?})
include hstep hloc

omit [CommRing k] [Algebra k K] in
/-- Two generators with a word `q` between them act on labels that they do not change, or on
different labels: their operators commute on the paths. -/
theorem labelOp_labelOp_of_isPath {g g' : G} {q : List L}
    (hg : reg g = wordAct act (q ++ dom g') (reg g')) {t : List Λ}
    (ht : IsPath ok step (reg g') (dom g ++ q ++ dom g') t) :
    labelOp loc ((cod g).length + q.length) 0 g'
        (labelOp loc 0 (q.length + (dom g').length) g (Finsupp.single t 1)) =
      labelOp loc 0 (q.length + (cod g').length) g
        (labelOp loc ((dom g).length + q.length) 0 g' (Finsupp.single t 1)) := by
  obtain ⟨hs, e, he, hok⟩ := ht
  rw [List.append_assoc] at hs
  obtain ⟨A, c, R, rfl, hA, hR⟩ := isChain_append_iff.1 hs
  obtain ⟨Bq, d, W, eR, hBq, hW⟩ := isChain_append_iff.1 hR
  have he' : (c :: R).getLast? = some e := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at he
    exact he
  -- the two paths on which the local operators act
  have ht₁ : IsPath ok step (reg g) (dom g) (A ++ [c]) := by
    refine ⟨hA, c, by simp, ?_⟩
    rw [hg]
    exact hR.ok_head hstep he' hok
  have ht₂ : IsPath ok step (reg g') (dom g') (d :: W) := by
    refine ⟨hW, e, ?_, hok⟩
    rw [eR, List.getLast?_append_of_ne_nil _ (by simp)] at he'
    exact he'
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, Bq ++ [d] = c :: B₀ := by
    cases Bq with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eR
      exact ⟨[], by simp [eR.1]⟩
    | cons c' Bq' =>
      simp only [List.cons_append, List.cons.injEq] at eR
      exact ⟨Bq' ++ [d], by simp [eR.1]⟩
  have hlA : A.length = (dom g).length := by
    have := hA.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hlR : R.length = q.length + (dom g').length := by
    have := hR.length_eq
    simp only [List.length_append, List.length_cons] at this
    omega
  have hlBq : Bq.length = q.length := by
    have := hBq.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hlB₀ : B₀.length = q.length := by
    have := congrArg List.length hB₀
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hlW : W.length = (dom g').length := by
    have := hW.length_eq
    simp only [List.length_cons] at this
    omega
  have hφ := hloc g _ ht₁
  have hφ' := hloc g' _ ht₂
  have key1 : labelOp loc ((cod g).length + q.length) 0 g'
      (labelOp loc 0 (q.length + (dom g').length) g (Finsupp.single (A ++ c :: R) 1)) =
      splice K Bq (loc g (A ++ [c])) (loc g' (d :: W)) := by
    have e1 : A ++ c :: R = [] ++ (A ++ [c]) ++ R := by simp
    rw [e1, labelOp_single_context loc g (p := 0) (pre := []) rfl hlR]
    refine map_eq_of_forall_single ((labelOp loc ((cod g).length + q.length) 0 g').comp
      (embed K [] R)) ((splice K Bq).flip (loc g' (d :: W))) (fun u hu => ?_) hφ
    obtain ⟨hu₁, -, hu₃⟩ := hu
    rw [List.getLast?_concat] at hu₃
    obtain ⟨U, rfl⟩ : ∃ U, u = U ++ [c] := by
      rcases List.eq_nil_or_concat u with rfl | ⟨U, c', rfl⟩
      · simp at hu₃
      · rw [List.concat_eq_append, List.getLast?_concat, Option.some.injEq] at hu₃
        exact ⟨U, by rw [hu₃, List.concat_eq_append]⟩
    have hlU : U.length = (cod g).length := by
      have := hu₁.length_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    have e2 : [] ++ (U ++ [c]) ++ R = (U ++ Bq) ++ (d :: W) ++ [] := by
      simp [eR]
    rw [LinearMap.comp_apply, embed_single, LinearMap.flip_apply, splice_single_left, e2,
      labelOp_single_context loc g' (q := 0) (post := [])
        (by simp only [List.length_append]; omega) rfl]
    simp
  have key2 : labelOp loc 0 (q.length + (cod g').length) g
      (labelOp loc ((dom g).length + q.length) 0 g' (Finsupp.single (A ++ c :: R) 1)) =
      splice K Bq (loc g (A ++ [c])) (loc g' (d :: W)) := by
    have e1 : A ++ c :: R = (A ++ Bq) ++ (d :: W) ++ [] := by simp [eR]
    rw [e1, labelOp_single_context loc g' (q := 0) (post := [])
      (by simp only [List.length_append]; omega) rfl]
    refine map_eq_of_forall_single ((labelOp loc 0 (q.length + (cod g').length) g).comp
      (embed K (A ++ Bq) [])) (splice K Bq (loc g (A ++ [c]))) (fun w hw => ?_) hφ'
    obtain ⟨hw₁, hw₂, -⟩ := hw
    obtain ⟨d', W', rfl⟩ := hw₁.exists_cons
    simp only [List.head?_cons, Option.some.injEq] at hw₂
    subst hw₂
    have hlW' : W'.length = (cod g').length := by
      have := hw₁.length_eq
      simp only [List.length_cons] at this
      omega
    have e2 : A ++ Bq ++ d' :: W' ++ [] = [] ++ (A ++ [c]) ++ (B₀ ++ W') := by
      have : Bq ++ d' :: W' = c :: (B₀ ++ W') := by
        rw [← List.cons_append, ← hB₀]
        simp
      simp [List.append_assoc, this]
    rw [LinearMap.comp_apply, embed_single, e2,
      labelOp_single_context loc g (p := 0) (pre := []) rfl
        (by simp only [List.length_append]; omega)]
    refine (splice_single_right hB₀ W' ?_).symm
    refine Finsupp.supported_mono (fun u hu => ?_) hφ
    exact hu.2.2.trans (List.getLast?_concat ..)
  rw [key1, key2]

end Exchange

section Relations

variable [Algebra k K] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {ok : X → Λ → Prop} {step : L → Λ → Λ → Prop} {loc : G → List Λ → (List Λ →₀ K)}

variable (hstep : ∀ l a c d, step l c d → ok a d → ok (act l a) c)
  (hloc : ∀ g t, IsPath ok step (reg g) (dom g) t →
    loc g t ∈ Finsupp.supported K K
      {t' | IsChain step (cod g) t' ∧ t'.head? = t.head? ∧ t'.getLast? = t.getLast?})
include hstep hloc

/-- The operators of the interchange elements vanish on the paths of their source. -/
theorem pathOp_exch {a : X} {x y : List L} {ρ : PreCell k L G}
    (hρ : ρ ∈ exch k act reg dom cod a x y) {s : List Λ} (hs : IsPath ok step a x s) :
    pathOp k loc ρ (Finsupp.single s 1) = 0 := by
  obtain ⟨p, g, q, g', r, h1, -, rfl⟩ := hρ
  simp only [isDiag_cons_iff, isDiag_nil_iff] at h1
  obtain ⟨hg, -, rfl, hr, hg', -, rfl⟩ := h1
  have ex : p ++ dom g ++ (q ++ dom g' ++ r) = p ++ (dom g ++ q ++ dom g') ++ r := by simp
  rw [ex] at hs
  obtain ⟨pre, t, post, rfl, hpre, hpost, ht, -⟩ := hs.exists_context hstep
  rw [← hr] at ht
  have hg2 : reg g = wordAct act (q ++ dom g') (reg g') := by
    rw [hg, hr, ← wordAct_append, List.append_assoc]
  have hs1 : (Finsupp.single (pre ++ t ++ post) (1 : K)) = embed K pre post (Finsupp.single t 1) :=
    (embed_single pre post t 1).symm
  have inner := labelOp_labelOp_of_isPath hstep hloc hg2 ht
  rw [map_sub, LinearMap.sub_apply, pathOp_mul, pathOp_mul, LinearMap.comp_apply,
    LinearMap.comp_apply, pathOp_ι, pathOp_ι, pathOp_ι, pathOp_ι, hs1]
  simp only [List.length_append]
  rw [labelOp_embed (loc := loc) g hpre hpost 0 (q.length + (dom g').length) (by ring) (by ring),
    labelOp_embed (loc := loc) g' hpre hpost ((cod g).length + q.length) 0 (by ring) (by ring),
    labelOp_embed (loc := loc) g' hpre hpost ((dom g).length + q.length) 0 (by ring) (by ring),
    labelOp_embed (loc := loc) g hpre hpost 0 (q.length + (cod g').length) (by ring) (by ring),
    inner, sub_self]

variable {R : X → List L → List L → Set (PreCell k L G)}

/-- If the operators of the given relations vanish on the paths of their sources, then the
operator of every relation between two words vanishes on the combinations of paths of its
source. -/
theorem pathOp_eq_zero_of_mem_ideal
    (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
      ∀ s, IsPath ok step b x s → pathOp k loc ρ (Finsupp.single s 1) = 0)
    {a : X} {x y : List L} {m : PreCell k L G} (hm : m ∈ ideal k act reg dom cod R a x y)
    {v : List Λ →₀ K} (hv : v ∈ Finsupp.supported K K {s | IsPath ok step a x s}) :
    pathOp k loc m v = 0 := by
  induction hm using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨u, w, x', y', ρ, α, β, hρ, hρc, hα, -, rfl⟩ := hm
    rw [pathOp_mul, pathOp_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    have h0 : pathOp k loc (whisk k u w ρ) (pathOp k loc α v) = 0 := by
      refine map_eq_zero_of_forall_single _ (fun s hs => ?_) (pathOp_mem_paths hstep hloc hα hv)
      obtain ⟨pre, t, post, rfl, hpre, hpost, ht, -⟩ := IsPath.exists_context hstep hs
      have e := LinearMap.congr_fun (pathOp_whisk_comp_embed loc u w hpre hpost ρ)
        (Finsupp.single t 1)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single] at e
      rw [e]
      have h1 : pathOp k loc ρ (Finsupp.single t 1) = 0 := by
        rcases hρ with hρ | hρ
        · exact hR _ _ _ _ hρ hρc t ht
        · exact pathOp_exch hstep hloc hρ ht
      rw [h1, map_zero]
    rw [h0, map_zero]
  | zero => simp
  | add m n _ _ ihm ihn => rw [map_add, LinearMap.add_apply, ihm, ihn, add_zero]
  | smul c m _ ihm => rw [map_smul, LinearMap.smul_apply, ihm, smul_zero]

/-- With a path model, no multiple of the empty diagram of a word that has a path by a scalar
whose image in the algebra of coefficients of the model is not zero is a relation. -/
theorem smul_one_notMem_ideal_of_isPath
    (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
      ∀ s, IsPath ok step b x s → pathOp k loc ρ (Finsupp.single s 1) = 0)
    {a : X} {x : List L} {s : List Λ} (hs : IsPath ok step a x s) {r : k}
    (hr : algebraMap k K r ≠ 0) :
    r • (1 : PreCell k L G) ∉ ideal k act reg dom cod R a x x := by
  intro h0
  have h1 := pathOp_eq_zero_of_mem_ideal hstep hloc hR h0
    (Finsupp.single_mem_supported K (1 : K) (show s ∈ {s | IsPath ok step a x s} from hs))
  rw [map_smul, pathOp_one, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_single,
    Finsupp.single_eq_zero, Algebra.smul_def, mul_one] at h1
  exact hr h1

end Relations

end PresentedBicategory
