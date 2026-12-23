/-
State models of 2-categories given by generators and relations.
-/
import Canon.Lemmas.Bicategory.PresentedCharacter
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Algebra.Opposite

/-!
# State models of presented 2-categories

A state model of a presented 2-category `PresentedBicategory k act reg dom cod R` is a
representation on free modules given by local rules. Every object `a` has a set of labels, the
labels `c` with `ok a c`. A word with `n` letters cuts the line into `n + 1` regions, each one
over an object (`PresentedBicategory.regions`), and a state of the word is a list of labels, one
allowed label for every region (`PresentedBicategory.IsState`). A generating 2-morphism `g` has
a local operator `loc g`, which sends a state of its source to a combination of lists of labels.
A layer `(u, g, v)` acts on the labels between the first `u.length` and the last `v.length`
ones (`PresentedBicategory.labelOp`), and this extends to an algebra map from the free algebra
on the layers to the opposite of the algebra of operators on the combinations of lists
(`PresentedBicategory.stateHom`, `PresentedBicategory.stateOp`).

* `PresentedBicategory.stateOp_mem_states`: if the local operators send states to combinations
  of states, then so does the operator of a span of diagrams.
* `PresentedBicategory.labelOp_labelOp_of_ne_nil`: the operators of two generators that are
  separated by at least one strand commute on the states.
* `PresentedBicategory.labelOp_labelOp_of_join`: the operators of two generators side by side
  commute on the states when the local operators are linear for an associative multiplication
  of the labels of the region between them.
* `PresentedBicategory.stateOp_eq_zero_of_mem_ideal`: if moreover the operators of the given
  relations vanish on the states, then the operator of every relation between two words
  vanishes on the combinations of states of its source.
-/

universe u₁ u₂ u₃ u₄ u₅

open CategoryTheory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₅} {k : Type u₄} [CommRing k]

section Regions

variable (act : L → X → X)

/-- The objects of the regions of a word strictly on the left of its base object `a`, from left
to right: the target of the word comes first. -/
def regionsLeft (a : X) : List L → List X
  | [] => []
  | l :: w => wordAct act (l :: w) a :: regionsLeft a w

/-- The objects of all the regions of a word with base object `a`, from left to right: the
target of the word comes first and `a` last. -/
def regions (a : X) (w : List L) : List X := regionsLeft act a w ++ [a]

variable {act}

/-- A word has as many regions on the left of its base object as letters. -/
@[simp]
theorem length_regionsLeft (a : X) (w : List L) : (regionsLeft act a w).length = w.length := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [regionsLeft, ih]

/-- A word with `n` letters has `n + 1` regions. -/
@[simp]
theorem length_regions (a : X) (w : List L) : (regions act a w).length = w.length + 1 := by
  simp [regions]

/-- The regions on the left of the base object of a concatenation `u ++ w`: those of `u` over the
target of `w`, then those of `w`. -/
theorem regionsLeft_append (a : X) (u w : List L) :
    regionsLeft act a (u ++ w) = regionsLeft act (wordAct act w a) u ++ regionsLeft act a w := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    rw [List.cons_append, regionsLeft, regionsLeft, ih, wordAct_cons, wordAct_cons,
      wordAct_append, List.cons_append]

/-- The first region of a word is its target. -/
theorem regions_eq_cons (a : X) (w : List L) :
    regions act a w = wordAct act w a :: (regions act a w).tail := by
  cases w with
  | nil => rfl
  | cons l w => rfl

/-- The regions of a word `u ++ x ++ v`: those of `u`, those of `x` with both ends, and those
of `v` on the right of its target. -/
theorem regions_context (a : X) (u x v : List L) :
    regions act a (u ++ x ++ v) =
      regionsLeft act (wordAct act x (wordAct act v a)) u ++ regions act (wordAct act v a) x ++
        (regions act a v).tail := by
  have h : regionsLeft act a v ++ [a] = wordAct act v a :: (regions act a v).tail :=
    regions_eq_cons a v
  rw [regions, List.append_assoc, regionsLeft_append, regionsLeft_append, wordAct_append,
    List.append_assoc, List.append_assoc, h]
  simp [regions]

end Regions

section States

variable (act : L → X → X) (ok : X → Λ → Prop)

/-- A state of the word `w` with base object `a`: a list of labels, one for every region of
the word from left to right, each allowed by `ok` at the object of its region. -/
def IsState (a : X) (w : List L) (s : List Λ) : Prop := List.Forall₂ ok (regions act a w) s

variable {act ok}

/-- A state of a word has one label more than the word has letters. -/
theorem IsState.length_eq {a : X} {w : List L} {s : List Λ} (h : IsState act ok a w s) :
    s.length = w.length + 1 := by
  rw [← List.Forall₂.length_eq h, length_regions]

/-- A list related to a concatenation splits accordingly. -/
theorem forall₂_append_left {α β : Type*} {r : α → β → Prop} {l₁ l₂ : List α} {s : List β}
    (h : List.Forall₂ r (l₁ ++ l₂) s) :
    ∃ s₁ s₂, s = s₁ ++ s₂ ∧ List.Forall₂ r l₁ s₁ ∧ List.Forall₂ r l₂ s₂ := by
  induction l₁ generalizing s with
  | nil => exact ⟨[], s, rfl, List.Forall₂.nil, h⟩
  | cons x l₁ ih =>
    rw [List.cons_append, List.forall₂_cons_left_iff] at h
    obtain ⟨b, s', hb, hs', rfl⟩ := h
    obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := ih hs'
    exact ⟨b :: s₁, s₂, rfl, List.Forall₂.cons hb h₁, h₂⟩

/-- A state of `u ++ x ++ v` is made of labels for the regions of `u`, a state of `x`, and
labels for the regions of `v`. -/
theorem IsState.exists_context {a : X} {u x v : List L} {s : List Λ}
    (h : IsState act ok a (u ++ x ++ v) s) :
    ∃ pre t post, s = pre ++ t ++ post ∧ pre.length = u.length ∧ post.length = v.length ∧
      List.Forall₂ ok (regionsLeft act (wordAct act x (wordAct act v a)) u) pre ∧
      IsState act ok (wordAct act v a) x t ∧ List.Forall₂ ok (regions act a v).tail post := by
  rw [IsState, regions_context] at h
  obtain ⟨s₁, post, rfl, h₁, h₂⟩ := forall₂_append_left h
  obtain ⟨pre, t, rfl, h₃, h₄⟩ := forall₂_append_left h₁
  refine ⟨pre, t, post, rfl, ?_, ?_, h₃, h₄, h₂⟩
  · rw [← h₃.length_eq, length_regionsLeft]
  · rw [← h₂.length_eq, List.length_tail, length_regions, Nat.add_sub_cancel]

/-- Labels for the regions of `u`, a state of `x` and labels for the regions of `v` make up a
state of `u ++ x ++ v`. -/
theorem isState_context {a : X} {u x v : List L} {pre t post : List Λ}
    (h₁ : List.Forall₂ ok (regionsLeft act (wordAct act x (wordAct act v a)) u) pre)
    (h₂ : IsState act ok (wordAct act v a) x t)
    (h₃ : List.Forall₂ ok (regions act a v).tail post) :
    IsState act ok a (u ++ x ++ v) (pre ++ t ++ post) := by
  rw [IsState, regions_context]
  exact List.rel_append (List.rel_append h₁ h₂) h₃

end States

section Operators

variable (k) in
/-- The linear map on combinations of lists of labels that writes the labels `pre` before and
the labels `post` after every list. -/
noncomputable def embed (pre post : List Λ) : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) :=
  Finsupp.lmapDomain k k fun t => pre ++ t ++ post

/-- Writing labels around a single list. -/
@[simp]
theorem embed_single (pre post t : List Λ) (c : k) :
    embed k pre post (Finsupp.single t c) = Finsupp.single (pre ++ t ++ post) c :=
  Finsupp.mapDomain_single

/-- Writing labels around a combination of lists twice is writing the concatenated labels. -/
theorem embed_embed (pre pre' post post' : List Λ) (v : List Λ →₀ k) :
    embed k pre post (embed k pre' post' v) = embed k (pre ++ pre') (post' ++ post) v := by
  rw [embed, embed, embed, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext t
  simp

/-- A list with at least `p + q` entries is a list of `p` entries, a middle part and a list of
`q` entries. -/
theorem exists_eq_append_append (t : List Λ) {p q : ℕ} (h : p + q ≤ t.length) :
    ∃ t₁ tm t₂, t = t₁ ++ tm ++ t₂ ∧ t₁.length = p ∧ t₂.length = q := by
  refine ⟨t.take p, (t.drop p).take (t.length - q - p), t.drop (t.length - q), ?_, ?_, ?_⟩
  · have e : t.drop (t.length - q) = (t.drop p).drop (t.length - q - p) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [e, List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rw [List.length_take]
    omega
  · rw [List.length_drop]
    omega

variable (loc : G → List Λ → (List Λ →₀ k))

/-- The operator of the generator `g` acting on the labels of a list between its first `p` and
its last `q` entries, through `loc g`; lists with fewer than `p + q` entries are sent to
zero. -/
noncomputable def labelOp (p q : ℕ) (g : G) : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) :=
  Finsupp.lift (List Λ →₀ k) k (List Λ) fun s =>
    if p + q ≤ s.length then
      embed k (s.take p) (s.drop (s.length - q)) (loc g ((s.drop p).take (s.length - q - p)))
    else 0

/-- The operator of a generator on a single list. -/
theorem labelOp_single (p q : ℕ) (g : G) (s : List Λ) :
    labelOp loc p q g (Finsupp.single s 1) =
      if p + q ≤ s.length then
        embed k (s.take p) (s.drop (s.length - q)) (loc g ((s.drop p).take (s.length - q - p)))
      else 0 := by
  simp [labelOp]

/-- The operator of a generator on a list with `p` entries before and `q` entries after the
part `t`. -/
theorem labelOp_single_context {p q : ℕ} (g : G) {pre t post : List Λ} (hpre : pre.length = p)
    (hpost : post.length = q) :
    labelOp loc p q g (Finsupp.single (pre ++ t ++ post) 1) = embed k pre post (loc g t) := by
  subst hpre hpost
  rw [labelOp_single, if_pos (by simp only [List.length_append]; omega)]
  have e1 : (pre ++ t ++ post).take pre.length = pre := by
    rw [List.append_assoc, List.take_left']
    rfl
  have e2 : (pre ++ t ++ post).drop ((pre ++ t ++ post).length - post.length) = post := by
    have h : (pre ++ t ++ post).length - post.length = (pre ++ t).length := by
      simp only [List.length_append]
      omega
    rw [h, List.drop_left']
    rfl
  have e3 : ((pre ++ t ++ post).drop pre.length).take
      ((pre ++ t ++ post).length - post.length - pre.length) = t := by
    have h : (pre ++ t ++ post).length - post.length - pre.length = t.length := by
      simp only [List.length_append]
      omega
    rw [h, List.append_assoc, List.drop_left' rfl, List.take_left' rfl]
  rw [e1, e2, e3]

/-- The operator of a generator vanishes on the lists that are too short. -/
theorem labelOp_single_of_lt {p q : ℕ} (g : G) {s : List Λ} (h : s.length < p + q) :
    labelOp loc p q g (Finsupp.single s 1) = 0 := by
  rw [labelOp_single, if_neg (by omega)]

/-- Writing labels around a list commutes with the operators of the generators. -/
theorem labelOp_comp_embed {p q : ℕ} (g : G) {pre post : List Λ} (hpre : pre.length = p)
    (hpost : post.length = q) (p' q' : ℕ) :
    labelOp loc (p + p') (q' + q) g ∘ₗ embed k pre post =
      embed k pre post ∘ₗ labelOp loc p' q' g := by
  apply Finsupp.lhom_ext
  intro t c
  rw [← Finsupp.smul_single_one t c]
  simp only [map_smul]
  congr 1
  simp only [LinearMap.comp_apply, embed_single]
  by_cases h : p' + q' ≤ t.length
  · obtain ⟨t₁, tm, t₂, rfl, h₁, h₂⟩ := exists_eq_append_append t h
    have e : pre ++ (t₁ ++ tm ++ t₂) ++ post = (pre ++ t₁) ++ tm ++ (t₂ ++ post) := by
      simp
    rw [e, labelOp_single_context loc g (by simp [hpre, h₁]) (by simp [hpost, h₂]),
      labelOp_single_context loc g h₁ h₂, embed_embed]
  · rw [labelOp_single_of_lt loc g (by simp; omega), labelOp_single_of_lt loc g (by omega),
      map_zero]

end Operators

section StateHom

variable (loc : G → List Λ → (List Λ →₀ k))

/-- The algebra map from the free algebra on the layers to the opposite of the algebra of
operators on combinations of lists of labels: the layer `(u, g, v)` goes to the operator of `g`
on the labels between the first `u.length` and the last `v.length` ones. The opposite algebra
appears because a product of diagrams is read from left to right. -/
noncomputable def stateHom : PreCell k L G →ₐ[k] (Module.End k (List Λ →₀ k))ᵐᵒᵖ :=
  FreeAlgebra.lift k fun l => MulOpposite.op (labelOp loc l.1.length l.2.2.length l.2.1)

/-- The operator of a span of diagrams on combinations of lists of labels. -/
noncomputable def stateOp : PreCell k L G →ₗ[k] (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (stateHom loc).toLinearMap

/-- The operator of a layer is the operator of its generator between the labels of its two words. -/
@[simp]
theorem stateOp_ι (l : Layer L G) :
    stateOp loc (FreeAlgebra.ι k l) = labelOp loc l.1.length l.2.2.length l.2.1 := by
  simp [stateOp, stateHom]

/-- The operator of the empty diagram is the identity. -/
@[simp]
theorem stateOp_one : stateOp loc (1 : PreCell k L G) = LinearMap.id := by
  simp [stateOp]
  rfl

/-- The operator of a product of spans of diagrams: the first factor acts first. -/
theorem stateOp_mul (m n : PreCell k L G) :
    stateOp loc (m * n) = stateOp loc n ∘ₗ stateOp loc m := by
  simp [stateOp]
  rfl

/-- The operator of a scalar multiple of the empty diagram is the multiplication by the scalar. -/
theorem stateOp_algebraMap (r : k) :
    stateOp loc (algebraMap k (PreCell k L G) r) = r • LinearMap.id := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, stateOp_one]

/-- Writing words around a span of diagrams and labels around a list: the operator of the
whiskered span acts on the middle part of the list. -/
theorem stateOp_whisk_comp_embed (u v : List L) {pre post : List Λ}
    (hpre : pre.length = u.length) (hpost : post.length = v.length) (m : PreCell k L G) :
    stateOp loc (whisk k u v m) ∘ₗ embed k pre post = embed k pre post ∘ₗ stateOp loc m := by
  induction m using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, stateOp_algebraMap]
    ext
    simp
  | grade1 l =>
    rw [whisk_ι, stateOp_ι, stateOp_ι]
    simp only [List.length_append]
    exact labelOp_comp_embed loc l.2.1 hpre hpost _ _
  | mul m n hm hn =>
    rw [map_mul, stateOp_mul, stateOp_mul, LinearMap.comp_assoc, hm, ← LinearMap.comp_assoc, hn,
      LinearMap.comp_assoc]
  | add m n hm hn =>
    rw [map_add, map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hm, hn]

end StateHom

section Cells

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L} {ok : X → Λ → Prop}
  {loc : G → List Λ → (List Λ →₀ k)}

/-- A linear map that sends the lists of a set into a submodule sends all combinations of
these lists into it. -/
theorem map_mem_of_forall_single {S : Set (List Λ)} {N : Submodule k (List Λ →₀ k)}
    (T : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k)) (h : ∀ s ∈ S, T (Finsupp.single s 1) ∈ N)
    {v : List Λ →₀ k} (hv : v ∈ Finsupp.supported k k S) : T v ∈ N := by
  have hle : Finsupp.supported k k S ≤ N.comap T := by
    rw [Finsupp.supported_eq_span_single]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  exact hle hv

/-- A linear map that vanishes on the lists of a set vanishes on all combinations of these
lists. -/
theorem map_eq_zero_of_forall_single {S : Set (List Λ)}
    (T : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k)) (h : ∀ s ∈ S, T (Finsupp.single s 1) = 0)
    {v : List Λ →₀ k} (hv : v ∈ Finsupp.supported k k S) : T v = 0 := by
  have := map_mem_of_forall_single (N := ⊥) T
    (fun s hs => (Submodule.mem_bot k).2 (h s hs)) hv
  exact (Submodule.mem_bot k).1 this

variable (hloc : ∀ g t, IsState act ok (reg g) (dom g) t →
  loc g t ∈ Finsupp.supported k k {t' | IsState act ok (reg g) (cod g) t'})
include hloc

/-- The operator of a layer of a diagram sends a state of the word at which the layer starts to
a combination of states of the word at which it ends. -/
theorem labelOp_mem_states {a : X} {l : Layer L G} (h1 : reg l.2.1 = wordAct act l.2.2 a)
    (h2 : wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1))
    {s : List Λ} (hs : IsState act ok a (l.1 ++ dom l.2.1 ++ l.2.2) s) :
    labelOp loc l.1.length l.2.2.length l.2.1 (Finsupp.single s 1) ∈
      Finsupp.supported k k {t | IsState act ok a (l.1 ++ cod l.2.1 ++ l.2.2) t} := by
  obtain ⟨pre, t, post, rfl, hpre, hpost, hU, ht, hV⟩ := hs.exists_context
  rw [labelOp_single_context loc _ hpre hpost]
  rw [← h1] at ht hU
  refine map_mem_of_forall_single (embed k pre post) (fun t' ht' => ?_) (hloc _ _ ht)
  rw [embed_single]
  refine Finsupp.single_mem_supported k 1 (isState_context ?_ ?_ hV)
  · rw [← h1, ← h2]
    exact hU
  · rw [← h1]
    exact ht'

/-- The operator of a span of diagrams from `x` to `y` sends combinations of states of `x` to
combinations of states of `y`. -/
theorem stateOp_mem_states {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) {v : List Λ →₀ k}
    (hv : v ∈ Finsupp.supported k k {s | IsState act ok a x s}) :
    stateOp loc m v ∈ Finsupp.supported k k {s | IsState act ok a y s} := by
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
      rw [List.map_cons, List.prod_cons, stateOp_mul, LinearMap.comp_apply]
      refine ih (map_mem_of_forall_single _ (fun s hs => ?_) hv) h4
      rw [stateOp_ι]
      exact labelOp_mem_states hloc h1 h2 hs
  | zero => simp
  | add m n _ _ ihm ihn =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ihm hv) (ihn hv)
  | smul c m _ ihm =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (ihm hv)

end Cells

section Exchange

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L} {ok : X → Λ → Prop}
  {loc : G → List Λ → (List Λ →₀ k)}

/-- Two linear maps that agree on the lists of a set agree on all combinations of these
lists. -/
theorem map_eq_of_forall_single {S : Set (List Λ)}
    (T T' : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k))
    (h : ∀ s ∈ S, T (Finsupp.single s 1) = T' (Finsupp.single s 1))
    {v : List Λ →₀ k} (hv : v ∈ Finsupp.supported k k S) : T v = T' v := by
  have := map_eq_zero_of_forall_single (T - T')
    (fun s hs => by rw [LinearMap.sub_apply, h s hs, sub_self]) hv
  rwa [LinearMap.sub_apply, sub_eq_zero] at this

/-- The operator of a generator on a combination of lists with the same `p` labels before and
the same `q` labels after. -/
theorem labelOp_embed {p q : ℕ} (g : G) {pre post : List Λ} (hpre : pre.length = p)
    (hpost : post.length = q) {P Q : ℕ} (p' q' : ℕ) (hP : P = p + p') (hQ : Q = q' + q)
    (v : List Λ →₀ k) :
    labelOp loc P Q g (embed k pre post v) = embed k pre post (labelOp loc p' q' g v) := by
  subst hP hQ
  exact LinearMap.congr_fun (labelOp_comp_embed loc g hpre hpost p' q') v

variable (k) in
/-- The bilinear map that glues two combinations of lists with the labels `B` in between. -/
noncomputable def glue (B : List Λ) : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) :=
  Finsupp.lift ((List Λ →₀ k) →ₗ[k] (List Λ →₀ k)) k (List Λ) fun u => embed k (u ++ B) []

/-- Gluing a single list on the left writes it, followed by the labels `B`, before every list. -/
theorem glue_single_left (B u : List Λ) (v : List Λ →₀ k) :
    glue k B (Finsupp.single u 1) v = embed k (u ++ B) [] v := by
  simp [glue]

/-- Gluing a single list on the right writes the labels `B`, followed by it, after every list. -/
theorem glue_single_right (B w : List Λ) (v : List Λ →₀ k) :
    glue k B v (Finsupp.single w 1) = embed k [] (B ++ w) v := by
  have h : (glue k B).flip (Finsupp.single w 1) = embed k [] (B ++ w) := by
    apply Finsupp.lhom_ext
    intro u c
    rw [LinearMap.flip_apply, ← Finsupp.smul_single_one u c, map_smul, map_smul,
      LinearMap.smul_apply, glue_single_left, embed_single, embed_single]
    simp
  exact LinearMap.congr_fun h v

variable (hloc : ∀ g t, IsState act ok (reg g) (dom g) t →
  loc g t ∈ Finsupp.supported k k {t' | IsState act ok (reg g) (cod g) t'})
include hloc

/-- Two generators with a nonempty word between them act on different labels: their operators
commute. -/
theorem labelOp_labelOp_of_ne_nil {g g' : G} {q : List L} (hq : q ≠ []) {t : List Λ}
    (hg : reg g = wordAct act (q ++ dom g') (reg g'))
    (ht : IsState act ok (reg g') (dom g ++ q ++ dom g') t) :
    labelOp loc ((cod g).length + q.length) 0 g'
        (labelOp loc 0 (q.length + (dom g').length) g (Finsupp.single t 1)) =
      labelOp loc 0 (q.length + (cod g').length) g
        (labelOp loc ((dom g).length + q.length) 0 g' (Finsupp.single t 1)) := by
  have ht1 : IsState act ok (reg g') ([] ++ dom g ++ (q ++ dom g')) t := by
    simpa [List.append_assoc] using ht
  obtain ⟨pre1, t1, post1, e1, hpre1, hpost1, -, hs1, -⟩ := ht1.exists_context
  have ht2 : IsState act ok (reg g') ((dom g ++ q) ++ dom g' ++ []) t := by
    simpa using ht
  obtain ⟨pre2, t2, post2, e2, hpre2, hpost2, -, hs2, -⟩ := ht2.exists_context
  obtain rfl : pre1 = [] := List.length_eq_zero_iff.1 hpre1
  obtain rfl : post2 = [] := List.length_eq_zero_iff.1 hpost2
  rw [← hg] at hs1
  rw [wordAct_nil] at hs2
  have hl1 := hs1.length_eq
  have hl2 := hs2.length_eq
  have hqpos : 0 < q.length := List.length_pos_of_ne_nil hq
  simp only [List.nil_append, List.append_nil, List.length_append] at e1 e2 hpre2 hpost1
  obtain ⟨B, rfl, rfl⟩ : ∃ B, pre2 = t1 ++ B ∧ post1 = B ++ t2 := by
    rw [e1] at e2
    rcases List.append_eq_append_iff.1 e2 with ⟨B, h1, h2⟩ | ⟨C, h1, h2⟩
    · exact ⟨B, h1, h2⟩
    · have hC : C = [] := by
        have := congrArg List.length h1
        simp only [List.length_append] at this
        exact List.length_eq_zero_iff.1 (by omega)
      subst hC
      exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
  simp only [List.length_append] at hpre2 hpost1
  have hB : B.length + 1 = q.length := by omega
  have hφ := hloc g t1 hs1
  have hφ' := hloc g' t2 hs2
  -- both sides are the glued product of the two local images
  have e3 : t = [] ++ t1 ++ (B ++ t2) := by simp [e1]
  have e4 : t = (t1 ++ B) ++ t2 ++ [] := by simp [e1]
  have key1 : labelOp loc ((cod g).length + q.length) 0 g'
      (labelOp loc 0 (q.length + (dom g').length) g (Finsupp.single t 1)) =
      glue k B (loc g t1) (loc g' t2) := by
    conv_lhs => rw [e3]
    rw [labelOp_single_context loc g (p := 0) (pre := []) rfl
      (by simp only [List.length_append]; omega)]
    refine map_eq_of_forall_single ((labelOp loc ((cod g).length + q.length) 0 g').comp
      (embed k [] (B ++ t2))) ((glue k B).flip (loc g' t2)) (fun u hu => ?_) hφ
    have hu' : u.length = (cod g).length + 1 := IsState.length_eq hu
    rw [LinearMap.comp_apply, embed_single, LinearMap.flip_apply, glue_single_left]
    have e5 : [] ++ u ++ (B ++ t2) = (u ++ B) ++ t2 ++ [] := by simp
    rw [e5, labelOp_single_context loc g' (q := 0) (post := [])
      (by simp only [List.length_append]; omega) rfl]
  have key2 : labelOp loc 0 (q.length + (cod g').length) g
      (labelOp loc ((dom g).length + q.length) 0 g' (Finsupp.single t 1)) =
      glue k B (loc g t1) (loc g' t2) := by
    conv_lhs => rw [e4]
    rw [labelOp_single_context loc g' (q := 0) (post := [])
      (by simp only [List.length_append]; omega) rfl]
    refine map_eq_of_forall_single ((labelOp loc 0 (q.length + (cod g').length) g).comp
      (embed k (t1 ++ B) [])) (glue k B (loc g t1)) (fun w hw => ?_) hφ'
    have hw' : w.length = (cod g').length + 1 := IsState.length_eq hw
    rw [LinearMap.comp_apply, embed_single, glue_single_right]
    have e5 : t1 ++ B ++ w ++ [] = [] ++ t1 ++ (B ++ w) := by simp
    rw [e5, labelOp_single_context loc g (p := 0) (pre := []) rfl
      (by simp only [List.length_append]; omega)]
  rw [key1, key2]

end Exchange

section Join

variable (k) (μ : Λ → Λ → Option Λ)

/-- The list obtained from two lists by multiplying the last label of the first with the first
label of the second, as a combination of lists: zero when one of the lists is empty or when the
product of the two labels is zero (`none`). -/
noncomputable def joinSingle (s s' : List Λ) : List Λ →₀ k :=
  match s.getLast?, s' with
  | some c, d :: W => (μ c d).elim 0 fun m => Finsupp.single (s.dropLast ++ m :: W) 1
  | _, _ => 0

/-- The bilinear map on combinations of lists of labels that multiplies the last label of the
first list with the first label of the second. -/
noncomputable def join : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) :=
  Finsupp.lift ((List Λ →₀ k) →ₗ[k] (List Λ →₀ k)) k (List Λ) fun s =>
    Finsupp.lift (List Λ →₀ k) k (List Λ) fun s' => joinSingle k μ s s'

variable {k μ}

/-- The join of two single lists. -/
theorem join_single_single (s s' : List Λ) :
    join k μ (Finsupp.single s 1) (Finsupp.single s' 1) = joinSingle k μ s s' := by
  simp [join]

/-- The join of a list ending with `c` and a list starting with `d`: the two labels are
replaced by their product. -/
theorem joinSingle_append_cons (U : List Λ) (c d : Λ) (W : List Λ) :
    joinSingle k μ (U ++ [c]) (d :: W) =
      (μ c d).elim 0 fun m => Finsupp.single (U ++ m :: W) 1 := by
  simp [joinSingle]

/-- The join of the one-label list `[c]` and a list starting with `d`. -/
theorem joinSingle_singleton_cons (c d : Λ) (W : List Λ) :
    joinSingle k μ [c] (d :: W) = (μ c d).elim 0 fun m => Finsupp.single (m :: W) 1 :=
  joinSingle_append_cons [] c d W

/-- The join of a list with the empty list is zero. -/
theorem joinSingle_nil_right (s : List Λ) : joinSingle k μ s [] = 0 := by
  unfold joinSingle
  split <;> simp_all

/-- The join of the empty list with a list is zero. -/
theorem joinSingle_nil_left (s : List Λ) : joinSingle k μ [] s = 0 := by
  simp [joinSingle]

/-- The join of the empty list with a combination of lists is zero. -/
theorem join_nil_left (v : List Λ →₀ k) : join k μ (Finsupp.single [] 1) v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => rw [map_add, hv, hv', add_zero]
  | single s a =>
    rw [← Finsupp.smul_single_one s a, map_smul, join_single_single, joinSingle_nil_left,
      smul_zero]

/-- The join of a combination of lists with the empty list is zero. -/
theorem join_nil_right (v : List Λ →₀ k) : join k μ v (Finsupp.single [] 1) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => rw [map_add, LinearMap.add_apply, hv, hv', add_zero]
  | single s a =>
    rw [← Finsupp.smul_single_one s a, map_smul, LinearMap.smul_apply, join_single_single,
      joinSingle_nil_right, smul_zero]

/-- Joining a list that ends with `c` to a combination of lists: the first label of every list
is multiplied by `c` on the left. -/
theorem join_single_append (U : List Λ) (c : Λ) (v : List Λ →₀ k) :
    join k μ (Finsupp.single (U ++ [c]) 1) v =
      embed k U [] (join k μ (Finsupp.single [c] 1) v) := by
  have h : join k μ (Finsupp.single (U ++ [c]) 1) =
      embed k U [] ∘ₗ join k μ (Finsupp.single [c] 1) := by
    apply Finsupp.lhom_ext
    intro s' a
    rw [← Finsupp.smul_single_one s' a]
    simp only [map_smul]
    congr 1
    rw [LinearMap.comp_apply, join_single_single, join_single_single]
    cases s' with
    | nil => rw [joinSingle_nil_right, joinSingle_nil_right, map_zero]
    | cons d W =>
      rw [joinSingle_append_cons, joinSingle_singleton_cons]
      cases μ c d with
      | none => simp
      | some m => simp
  exact LinearMap.congr_fun h v

/-- Joining a combination of lists to a list that starts with `d`: the last label of every list
is multiplied by `d` on the right. -/
theorem join_single_cons (d : Λ) (W : List Λ) (v : List Λ →₀ k) :
    join k μ v (Finsupp.single (d :: W) 1) =
      embed k [] W (join k μ v (Finsupp.single [d] 1)) := by
  have h : (join k μ).flip (Finsupp.single (d :: W) 1) =
      embed k [] W ∘ₗ (join k μ).flip (Finsupp.single [d] 1) := by
    apply Finsupp.lhom_ext
    intro s a
    rw [← Finsupp.smul_single_one s a]
    simp only [map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply, join_single_single,
      join_single_single]
    rcases List.eq_nil_or_concat s with rfl | ⟨U, c, rfl⟩
    · rw [joinSingle_nil_left, joinSingle_nil_left, map_zero]
    · rw [List.concat_eq_append, joinSingle_append_cons, joinSingle_append_cons]
      cases μ c d with
      | none => simp
      | some m => simp
  exact LinearMap.congr_fun h v

/-- The join is associative around a single label, when the product of the labels is. -/
theorem join_join_single (hassoc : ∀ c₁ c d, (μ c₁ c).bind (μ · d) = (μ c d).bind (μ c₁ ·))
    (c : Λ) (v w : List Λ →₀ k) :
    join k μ (join k μ v (Finsupp.single [c] 1)) w =
      join k μ v (join k μ (Finsupp.single [c] 1) w) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
  | single s a =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | single s' b =>
      rw [← Finsupp.smul_single_one s a, ← Finsupp.smul_single_one s' b]
      simp only [map_smul, LinearMap.smul_apply]
      congr 2
      rcases List.eq_nil_or_concat s with rfl | ⟨U, c₁, rfl⟩
      · rw [join_nil_left, join_nil_left, map_zero, LinearMap.zero_apply]
      · cases s' with
        | nil => rw [join_nil_right, join_nil_right, map_zero]
        | cons d W =>
          rw [List.concat_eq_append, join_single_single, join_single_single,
            joinSingle_append_cons, joinSingle_singleton_cons]
          have h := hassoc c₁ c d
          cases h1 : μ c₁ c with
          | none =>
            cases h2 : μ c d with
            | none => simp
            | some m' =>
              rw [h1, h2] at h
              simp only [Option.bind_none, Option.bind_some] at h
              simp [join_single_single, joinSingle_append_cons, ← h]
          | some m =>
            cases h2 : μ c d with
            | none =>
              rw [h1, h2] at h
              simp only [Option.bind_none, Option.bind_some] at h
              simp [join_single_single, joinSingle_append_cons, h]
            | some m' =>
              rw [h1, h2] at h
              simp only [Option.bind_some] at h
              simp [join_single_single, joinSingle_append_cons, h]

end Join

section Adjacent

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L} {ok : X → Λ → Prop}
  {loc : G → List Λ → (List Λ →₀ k)}

/-- A state of a word is a list of labels for the regions on the left of the base object
followed by a label for the base object. -/
theorem isState_iff_append {a : X} {x : List L} {s : List Λ} :
    IsState act ok a x s ↔
      ∃ A c, s = A ++ [c] ∧ List.Forall₂ ok (regionsLeft act a x) A ∧ ok a c := by
  constructor
  · intro h
    obtain ⟨A, s₂, rfl, hA, h₂⟩ := forall₂_append_left h
    rw [List.forall₂_cons_left_iff] at h₂
    obtain ⟨c, s', hc, hs', rfl⟩ := h₂
    rw [List.forall₂_nil_left_iff] at hs'
    subst hs'
    exact ⟨A, c, rfl, hA, hc⟩
  · rintro ⟨A, c, rfl, hA, hc⟩
    exact List.rel_append hA (List.Forall₂.cons hc List.Forall₂.nil)

/-- A state of a word is a label for the target of the word followed by labels for the other
regions. -/
theorem isState_iff_cons {a : X} {x : List L} {s : List Λ} :
    IsState act ok a x s ↔
      ∃ c B, s = c :: B ∧ ok (wordAct act x a) c ∧ List.Forall₂ ok (regions act a x).tail B := by
  rw [IsState, regions_eq_cons, List.forall₂_cons_left_iff]
  constructor
  · rintro ⟨c, B, hc, hB, rfl⟩
    exact ⟨c, B, rfl, hc, hB⟩
  · rintro ⟨c, B, rfl, hc, hB⟩
    exact ⟨c, B, hc, hB, rfl⟩

/-- A state of a concatenation `x ++ y` is made of labels for the regions of `x` on the left
of its base object, a label for this object, and labels for the other regions of `y`. -/
theorem IsState.exists_append_cons {a : X} {x y : List L} {t : List Λ}
    (h : IsState act ok a (x ++ y) t) :
    ∃ A c B, t = A ++ c :: B ∧ List.Forall₂ ok (regionsLeft act (wordAct act y a) x) A ∧
      ok (wordAct act y a) c ∧ List.Forall₂ ok (regions act a y).tail B := by
  have e : regions act a (x ++ y) = regionsLeft act (wordAct act y a) x ++ regions act a y := by
    rw [regions, regionsLeft_append, List.append_assoc, regions]
  rw [IsState, e] at h
  obtain ⟨A, t₂, rfl, hA, h₂⟩ := forall₂_append_left h
  obtain ⟨c, B, rfl, hc, hB⟩ := isState_iff_cons.1 h₂
  exact ⟨A, c, B, rfl, hA, hc, hB⟩

variable (hloc : ∀ g t, IsState act ok (reg g) (dom g) t →
  loc g t ∈ Finsupp.supported k k {t' | IsState act ok (reg g) (cod g) t'})
include hloc

/-- Two generators side by side act compatibly on the label of the region between them, when
their operators are linear for a multiplication of the labels: the operator of the left
generator is determined by its values on the states whose last label is the unit `u` of the
region on its right, that of the right generator by its values on the states whose first
label is the unit of the region on its left, and the multiplication is associative. -/
theorem labelOp_labelOp_of_join {μ : Λ → Λ → Option Λ}
    (hassoc : ∀ c₁ c d, (μ c₁ c).bind (μ · d) = (μ c d).bind (μ c₁ ·)) (u : X → Λ)
    (ha : ∀ g A c, IsState act ok (reg g) (dom g) (A ++ [c]) →
      loc g (A ++ [c]) = join k μ (loc g (A ++ [u (reg g)])) (Finsupp.single [c] 1))
    (hb : ∀ g c B, IsState act ok (reg g) (dom g) (c :: B) →
      loc g (c :: B) =
        join k μ (Finsupp.single [c] 1) (loc g (u (wordAct act (dom g) (reg g)) :: B)))
    {g g' : G} (hg : reg g = wordAct act (dom g') (reg g'))
    (hg' : wordAct act (dom g') (reg g') = wordAct act (cod g') (reg g')) {t : List Λ}
    (ht : IsState act ok (reg g') (dom g ++ dom g') t) :
    labelOp loc (cod g).length 0 g' (labelOp loc 0 (dom g').length g (Finsupp.single t 1)) =
      labelOp loc 0 (cod g').length g
        (labelOp loc (dom g).length 0 g' (Finsupp.single t 1)) := by
  obtain ⟨A, c, B, rfl, hA, hc, hB⟩ := ht.exists_append_cons
  rw [← hg] at hA hc
  have hsA : ∀ c', ok (reg g) c' → IsState act ok (reg g) (dom g) (A ++ [c']) := fun c' hc' =>
    isState_iff_append.2 ⟨A, c', rfl, hA, hc'⟩
  have hsB : ∀ c', ok (reg g) c' → IsState act ok (reg g') (dom g') (c' :: B) := fun c' hc' =>
    isState_iff_cons.2 ⟨c', B, rfl, hg ▸ hc', hB⟩
  have hlA : A.length = (dom g).length := by
    rw [← hA.length_eq, length_regionsLeft]
  have hlB : B.length = (dom g').length := by
    rw [← hB.length_eq, List.length_tail, length_regions, Nat.add_sub_cancel]
  have key1 : labelOp loc (cod g).length 0 g'
      (labelOp loc 0 (dom g').length g (Finsupp.single (A ++ c :: B) 1)) =
      join k μ (loc g (A ++ [c])) (loc g' (u (reg g) :: B)) := by
    have e : A ++ c :: B = [] ++ (A ++ [c]) ++ B := by simp
    rw [e, labelOp_single_context loc g (p := 0) (pre := []) rfl hlB]
    refine map_eq_of_forall_single ((labelOp loc (cod g).length 0 g').comp (embed k [] B))
      ((join k μ).flip (loc g' (u (reg g) :: B))) (fun s hs => ?_) (hloc g _ (hsA c hc))
    obtain ⟨U, c₂, rfl, hU, hc₂⟩ := isState_iff_append.1 hs
    have hlU : U.length = (cod g).length := by
      rw [← hU.length_eq, length_regionsLeft]
    have e' : [] ++ (U ++ [c₂]) ++ B = U ++ c₂ :: B ++ [] := by simp
    rw [LinearMap.comp_apply, embed_single, LinearMap.flip_apply, e',
      labelOp_single_context loc g' (q := 0) (post := []) hlU rfl, hb g' c₂ B (hsB c₂ hc₂),
      ← hg, join_single_append U c₂]
  have key2 : labelOp loc 0 (cod g').length g
      (labelOp loc (dom g).length 0 g' (Finsupp.single (A ++ c :: B) 1)) =
      join k μ (loc g (A ++ [u (reg g)])) (loc g' (c :: B)) := by
    have e : A ++ c :: B = A ++ c :: B ++ [] := by simp
    rw [e, labelOp_single_context loc g' (q := 0) (post := []) hlA rfl]
    refine map_eq_of_forall_single ((labelOp loc 0 (cod g').length g).comp (embed k A []))
      (join k μ (loc g (A ++ [u (reg g)]))) (fun s hs => ?_) (hloc g' _ (hsB c hc))
    obtain ⟨d₂, W, rfl, hd₂, hW⟩ := isState_iff_cons.1 hs
    rw [← hg', ← hg] at hd₂
    have hlW : W.length = (cod g').length := by
      rw [← hW.length_eq, List.length_tail, length_regions, Nat.add_sub_cancel]
    have e' : A ++ d₂ :: W ++ [] = [] ++ (A ++ [d₂]) ++ W := by simp
    rw [LinearMap.comp_apply, embed_single, e',
      labelOp_single_context loc g (p := 0) (pre := []) rfl hlW, ha g A d₂ (hsA d₂ hd₂),
      join_single_cons d₂ W]
  rw [key1, key2, ha g A c (hsA c hc), hb g' c B (hsB c hc), ← hg,
    join_join_single hassoc]

end Adjacent

section Relations

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L} {ok : X → Λ → Prop}
  {loc : G → List Λ → (List Λ →₀ k)}

variable (hloc : ∀ g t, IsState act ok (reg g) (dom g) t →
  loc g t ∈ Finsupp.supported k k {t' | IsState act ok (reg g) (cod g) t'})
  (hexch : ∀ g g' t, reg g = wordAct act (dom g') (reg g') →
    wordAct act (dom g') (reg g') = wordAct act (cod g') (reg g') →
    IsState act ok (reg g') (dom g ++ dom g') t →
    labelOp loc (cod g).length 0 g' (labelOp loc 0 (dom g').length g (Finsupp.single t 1)) =
      labelOp loc 0 (cod g').length g (labelOp loc (dom g).length 0 g' (Finsupp.single t 1)))
include hloc hexch

/-- The operators of the interchange elements vanish on the states of their source. -/
theorem stateOp_exch {a : X} {x y : List L} {ρ : PreCell k L G}
    (hρ : ρ ∈ exch k act reg dom cod a x y) {s : List Λ} (hs : IsState act ok a x s) :
    stateOp loc ρ (Finsupp.single s 1) = 0 := by
  obtain ⟨p, g, q, g', r, h1, -, rfl⟩ := hρ
  simp only [isDiag_cons_iff, isDiag_nil_iff] at h1
  obtain ⟨hg, -, rfl, hr, hg', -, rfl⟩ := h1
  have ex : p ++ dom g ++ (q ++ dom g' ++ r) = p ++ (dom g ++ q ++ dom g') ++ r := by simp
  rw [ex] at hs
  obtain ⟨pre, t, post, rfl, hpre, hpost, -, ht, -⟩ := hs.exists_context
  rw [← hr] at ht
  have hg2 : reg g = wordAct act (q ++ dom g') (reg g') := by
    rw [hg, hr, ← wordAct_append, List.append_assoc]
  have hs1 : (Finsupp.single (pre ++ t ++ post) (1 : k)) = embed k pre post (Finsupp.single t 1) :=
    (embed_single pre post t 1).symm
  have inner : labelOp loc ((cod g).length + q.length) 0 g'
        (labelOp loc 0 (q.length + (dom g').length) g (Finsupp.single t 1)) =
      labelOp loc 0 (q.length + (cod g').length) g
        (labelOp loc ((dom g).length + q.length) 0 g' (Finsupp.single t 1)) := by
    by_cases hq : q = []
    · subst hq
      simp only [List.length_nil, add_zero, zero_add]
      refine hexch g g' t ?_ hg' ?_
      · simpa using hg2
      · simpa using ht
    · exact labelOp_labelOp_of_ne_nil hloc hq hg2 ht
  rw [map_sub, LinearMap.sub_apply, stateOp_mul, stateOp_mul, LinearMap.comp_apply,
    LinearMap.comp_apply, stateOp_ι, stateOp_ι, stateOp_ι, stateOp_ι, hs1]
  simp only [List.length_append]
  rw [labelOp_embed (loc := loc) g hpre hpost 0 (q.length + (dom g').length) (by ring) (by ring),
    labelOp_embed (loc := loc) g' hpre hpost ((cod g).length + q.length) 0 (by ring) (by ring),
    labelOp_embed (loc := loc) g' hpre hpost ((dom g).length + q.length) 0 (by ring) (by ring),
    labelOp_embed (loc := loc) g hpre hpost 0 (q.length + (cod g').length) (by ring) (by ring),
    inner, sub_self]

variable {R : X → List L → List L → Set (PreCell k L G)}

/-- If the operators of the given relations vanish on the states of their sources, then the
operator of every relation between two words vanishes on the combinations of states of its
source. -/
theorem stateOp_eq_zero_of_mem_ideal
    (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
      ∀ s, IsState act ok b x s → stateOp loc ρ (Finsupp.single s 1) = 0)
    {a : X} {x y : List L} {m : PreCell k L G} (hm : m ∈ ideal k act reg dom cod R a x y)
    {v : List Λ →₀ k} (hv : v ∈ Finsupp.supported k k {s | IsState act ok a x s}) :
    stateOp loc m v = 0 := by
  induction hm using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨u, w, x', y', ρ, α, β, hρ, hρc, hα, -, rfl⟩ := hm
    rw [stateOp_mul, stateOp_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    have h0 : stateOp loc (whisk k u w ρ) (stateOp loc α v) = 0 := by
      refine map_eq_zero_of_forall_single _ (fun s hs => ?_) (stateOp_mem_states hloc hα hv)
      obtain ⟨pre, t, post, rfl, hpre, hpost, -, ht, -⟩ := IsState.exists_context hs
      have e := LinearMap.congr_fun (stateOp_whisk_comp_embed loc u w hpre hpost ρ)
        (Finsupp.single t 1)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single] at e
      rw [e]
      have h1 : stateOp loc ρ (Finsupp.single t 1) = 0 := by
        rcases hρ with hρ | hρ
        · exact hR _ _ _ _ hρ hρc t ht
        · exact stateOp_exch hloc hexch hρ ht
      rw [h1, map_zero]
    rw [h0, map_zero]
  | zero => simp
  | add m n _ _ ihm ihn => rw [map_add, LinearMap.add_apply, ihm, ihn, add_zero]
  | smul c m _ ihm => rw [map_smul, LinearMap.smul_apply, ihm, smul_zero]

end Relations

end PresentedBicategory
