/-
Chains on finite lists with coefficients and their cone homotopy.
-/
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Abel

/-!
# Chains on increasing lists

The finitely supported functions on lists of points, with coefficients in a module, form a chain
complex by the alternating sum of deleting a point; the empty list is the augmentation.  A
monotone map below the identity and below a point `s` contracts the part carried by the weakly
increasing lists, and the contraction only moves the first point down.

## Main results

* `FieldTheoryResults.BlobGluing.ListChains.listDiff_contract`: the contraction.
* `FieldTheoryResults.BlobGluing.ListChains.exists_listDiff_eq`: cycles with coefficients in a family of
  submodules indexed by the first point bound there.
-/

universe w

noncomputable section

namespace FieldTheoryResults.BlobGluing.ListChains

variable {R : Type*} [CommRing R] {P : Type} {B : Type w} [AddCommGroup B] [Module R B]

/-- Putting a point in front. -/
def consPoint (a : P) : (List P →₀ B) →ₗ[R] (List P →₀ B) :=
  Finsupp.lmapDomain B R (List.cons a)

/-- Mapping all the points. -/
def mapPoints (f : P → P) : (List P →₀ B) →ₗ[R] (List P →₀ B) :=
  Finsupp.lmapDomain B R (List.map f)

@[simp] theorem consPoint_single (a : P) (l : List P) (b : B) :
    consPoint (R := R) a (Finsupp.single l b) = Finsupp.single (a :: l) b := by
  simp [consPoint]

@[simp] theorem mapPoints_single (f : P → P) (l : List P) (b : B) :
    mapPoints (R := R) f (Finsupp.single l b) = Finsupp.single (l.map f) b := by
  simp [mapPoints]

/-- The differential of one list. -/
def diffOne : List P → B →ₗ[R] (List P →₀ B)
  | [] => 0
  | a :: l => Finsupp.lsingle l - consPoint a ∘ₗ diffOne l

/-- The alternating sum of deleting a point. -/
def listDiff : (List P →₀ B) →ₗ[R] (List P →₀ B) := Finsupp.lsum R diffOne

@[simp] theorem listDiff_single (l : List P) (b : B) :
    listDiff (R := R) (Finsupp.single l b) = diffOne (R := R) l b :=
  Finsupp.lsum_single R _ l b

/-- The differential of a list with a point in front. -/
theorem listDiff_consPoint (a : P) (z : List P →₀ B) :
    listDiff (R := R) (consPoint (R := R) a z) = z - consPoint (R := R) a (listDiff (R := R) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => simp only [map_add, h, h']; abel
  | single l b => simp [diffOne]

/-- Mapping the points commutes with the differential. -/
theorem listDiff_mapPoints (f : P → P) (z : List P →₀ B) :
    listDiff (R := R) (mapPoints (R := R) f z) = mapPoints (R := R) f (listDiff (R := R) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => simp only [map_add, h, h']
  | single l b =>
    induction l generalizing b with
    | nil => simp [diffOne]
    | cons a l ih =>
      have e : ∀ y : List P →₀ B, mapPoints (R := R) f (consPoint (R := R) a y) =
          consPoint (R := R) (f a) (mapPoints (R := R) f y) := fun y => by
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add y y' h h' => simp only [map_add, h, h']
        | single l b => simp
      simp only [mapPoints_single, listDiff_single] at ih
      simp [diffOne, e, ih]

/-- The prism from `g` to `h` on one list. -/
def prismOne (g h : P → P) : List P → B →ₗ[R] (List P →₀ B)
  | [] => 0
  | a :: l => Finsupp.lsingle (g a :: h a :: l.map h) - consPoint (g a) ∘ₗ prismOne g h l

/-- The prism from `g` to `h`. -/
def prism (g h : P → P) : (List P →₀ B) →ₗ[R] (List P →₀ B) := Finsupp.lsum R (prismOne g h)

@[simp] theorem prism_single (g h : P → P) (l : List P) (b : B) :
    prism (R := R) g h (Finsupp.single l b) = prismOne (R := R) g h l b :=
  Finsupp.lsum_single R _ l b

/-- The prism of a list with a point in front. -/
theorem prism_consPoint (g h : P → P) (a : P) (z : List P →₀ B) :
    prism (R := R) g h (consPoint (R := R) a z) =
      consPoint (R := R) (g a) (consPoint (R := R) (h a) (mapPoints (R := R) h z)) -
        consPoint (R := R) (g a) (prism (R := R) g h z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  | single l b => simp [prismOne]

/-- The prism is a homotopy from `g` to `h`. -/
theorem prism_spec (g h : P → P) (z : List P →₀ B) :
    listDiff (R := R) (prism (R := R) g h z) + prism (R := R) g h (listDiff (R := R) z) =
      mapPoints (R := R) h z - mapPoints (R := R) g z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h₁ h₂ =>
    simp only [map_add]
    rw [add_add_add_comm, h₁, h₂]
    abel
  | single l b =>
    induction l generalizing b with
    | nil => simp [diffOne, prismOne]
    | cons a l ih =>
      simp only [prism_single, listDiff_single, mapPoints_single] at ih
      have hm := listDiff_mapPoints (R := R) h (Finsupp.single l b)
      simp only [mapPoints_single, listDiff_single] at hm
      simp only [prism_single, listDiff_single, mapPoints_single, prismOne, diffOne,
        LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, map_sub,
        listDiff_consPoint, prism_consPoint, List.map_cons, hm, consPoint_single]
      have key := congrArg (consPoint (R := R) (g a)) (ih b)
      simp only [map_add, map_sub, consPoint_single] at key
      rw [eq_sub_iff_add_eq] at key
      rw [← key]
      abel

/-- The contraction at `s` by a map `g` below the identity and below `s`. -/
def contract (g : P → P) (s : P) : (List P →₀ B) →ₗ[R] (List P →₀ B) :=
  prism g id - prism g (fun _ => s) + consPoint s ∘ₗ mapPoints fun _ => s

/-- The contraction is one. -/
theorem listDiff_contract (g : P → P) (s : P) (z : List P →₀ B) :
    listDiff (R := R) (contract (R := R) g s z) + contract (R := R) g s (listDiff (R := R) z) =
      z := by
  have h₁ := prism_spec (R := R) g id z
  have h₂ := prism_spec (R := R) g (fun _ => s) z
  have hid : mapPoints (R := R) id z = z := by simp [mapPoints]
  simp only [contract, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add,
    map_sub, listDiff_consPoint, listDiff_mapPoints]
  rw [hid, ← eq_sub_iff_add_eq] at h₁
  rw [← eq_sub_iff_add_eq] at h₂
  rw [h₁, h₂]
  abel

variable [Preorder P] (V : P → Submodule R B)

open Classical in
/-- The coefficients allowed on a list of length `n`: it increases weakly and its coefficient
lies in the submodule of its first point. -/
def allowed (n : ℕ) (l : List P) : Submodule R B :=
  if l.length = n ∧ l.Pairwise (· ≤ ·) then
    match l with
    | [] => ⊤
    | a :: _ => V a
  else ⊥

/-- The chains of length `n` with allowed coefficients. -/
def admissible (n : ℕ) : Submodule R (List P →₀ B) :=
  ⨅ l, (allowed V n l).comap (Finsupp.lapply l)

theorem mem_admissible {n : ℕ} {z : List P →₀ B} :
    z ∈ admissible V n ↔ ∀ l, z l ∈ allowed V n l := by
  simp [admissible, Submodule.mem_iInf]

/-- A single list with an allowed coefficient is admissible. -/
theorem single_mem_admissible {n : ℕ} {l : List P} {b : B} (h : b ∈ allowed V n l) :
    Finsupp.single l b ∈ admissible V n := by
  classical
  refine (mem_admissible V).2 fun l' => ?_
  rw [Finsupp.single_apply]
  split
  · subst_vars; exact h
  · exact zero_mem _

theorem allowed_cons {n : ℕ} {a : P} {l : List P} {b : B} (hl : l.length = n)
    (hp : (a :: l).Pairwise (· ≤ ·)) (hb : b ∈ V a) : b ∈ allowed V (n + 1) (a :: l) := by
  classical
  rw [allowed, if_pos ⟨by simp [hl], hp⟩]
  exact hb

/-- The prism of a list is carried by increasing lists that start at the moved first point. -/
theorem prismOne_mem {g h : P → P} (hg : Monotone g) (hh : Monotone h) (hgh : ∀ x, g x ≤ h x)
    {b : B} : ∀ {l : List P}, l.Pairwise (· ≤ ·) →
      prismOne (R := R) g h l b ∈ Submodule.span R ((fun L => Finsupp.single L b) ''
        {L | L.length = l.length + 1 ∧ L.Pairwise (· ≤ ·) ∧ (∀ y ∈ L, ∃ x ∈ l, g x ≤ y) ∧
          L.head? = l.head?.map g})
  | [], _ => by simp [prismOne]
  | a :: l, hl => by
    obtain ⟨hal, hl'⟩ := List.pairwise_cons.1 hl
    have hfirst : ∀ x ∈ h a :: l.map h, g a ≤ x ∧ h a ≤ x := fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hgh a, le_rfl⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact ⟨(hgh a).trans (hh (hal x hx)), hh (hal x hx)⟩
    simp only [prismOne, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩) ?_
    · simp
    · exact List.pairwise_cons.2 ⟨fun y hy => (hfirst y hy).1, List.pairwise_cons.2
        ⟨fun y hy => (hfirst y (List.mem_cons_of_mem _ hy)).2, hl'.map h fun _ _ e => hh e⟩⟩
    · intro y hy
      refine ⟨a, List.mem_cons_self, ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · exact (hfirst y hy).1
    · simp
    · refine (show Submodule.map (consPoint (R := R) (g a)) _ ≤ _ from ?_)
        ⟨_, prismOne_mem hg hh hgh hl', rfl⟩
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨L, ⟨hlen, hp, hmem, -⟩, rfl⟩, rfl⟩
      have hlow : ∀ y ∈ L, g a ≤ y := fun y hy => by
        obtain ⟨x, hx, hxy⟩ := hmem y hy
        exact (hg (hal x hx)).trans hxy
      refine Submodule.subset_span ⟨g a :: L, ⟨by simp [hlen],
        List.pairwise_cons.2 ⟨hlow, hp⟩, fun y hy => ⟨a, List.mem_cons_self, ?_⟩, by simp⟩,
        (consPoint_single (R := R) (g a) L b).symm⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · exact hlow y hy

/-- The contraction keeps coefficients allowed, if they lie over the moved first point and over
`s`. -/
theorem contract_single_mem {g : P → P} {s : P} (hg : Monotone g) (hgid : ∀ x, g x ≤ x)
    (hgs : ∀ x, g x ≤ s) {n : ℕ} {l : List P} {b : B} (hn : l.length = n)
    (hl : l.Pairwise (· ≤ ·)) (hb : ∀ a ∈ l.head?, b ∈ V (g a)) (hs : b ∈ V s) :
    contract (R := R) g s (Finsupp.single l b) ∈ admissible V (n + 1) := by
  have key : ∀ h : P → P, Monotone h → (∀ x, g x ≤ h x) →
      prismOne (R := R) g h l b ∈ admissible V (n + 1) := fun h hh hgh => by
    refine Submodule.span_le.2 ?_ (prismOne_mem hg hh hgh hl)
    rintro _ ⟨L, ⟨hlen, hp, -, hhead⟩, rfl⟩
    refine single_mem_admissible V ?_
    match L, l, hlen, hhead with
    | a' :: L', a :: l', hlen, hhead =>
      obtain rfl : a' = g a := by simpa using hhead
      exact allowed_cons V (by simp at hlen hn; omega) hp (hb a (by simp))
    | a' :: L', [], hlen, hhead => simp at hhead
  simp only [contract, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    prism_single, mapPoints_single, consPoint_single]
  refine add_mem (sub_mem (key id monotone_id hgid) (key _ monotone_const hgs))
    (single_mem_admissible V (allowed_cons V (by simp [hn]) ?_ hs))
  refine List.pairwise_iff_forall_sublist.2 fun {x y} hxy => ?_
  have hx := hxy.subset (a := x) (by simp)
  have hy := hxy.subset (a := y) (by simp)
  simp only [List.mem_cons, List.mem_map] at hx hy
  have : x = s := hx.elim id fun ⟨_, _, e⟩ => e.symm
  have hys : y = s := hy.elim id fun ⟨_, _, e⟩ => e.symm
  rw [this, hys]

/-- **Cone contraction.** If every coefficient is a finite sum of parts, each with a monotone
map below the identity and below a point at which the part is allowed, and allowed parts stay
allowed at the moved point, then admissible cycles bound admissible chains. -/
theorem exists_listDiff_eq {I : Type*} (π : I → B →ₗ[R] B)
    (hsum : ∀ b, ∃ E : Finset I, (∀ e ∉ E, π e b = 0) ∧ ∑ e ∈ E, π e b = b)
    (s : I → P) (g : I → P → P) (hg : ∀ e, Monotone (g e)) (hgid : ∀ e x, g e x ≤ x)
    (hgs : ∀ e x, g e x ≤ s e) (htop : ∀ e b, π e b ∈ V (s e))
    (hV : ∀ e x b, b ∈ V x → π e b ∈ V (g e x)) {n : ℕ} {z : List P →₀ B}
    (hz : z ∈ admissible V n) (hd : listDiff (R := R) z = 0) :
    ∃ w ∈ admissible V (n + 1), listDiff (R := R) w = z := by
  classical
  choose E hE hEsum using hsum
  let T := z.support.biUnion fun l => E (z l)
  let part : I → (List P →₀ B) →ₗ[R] (List P →₀ B) := fun e => Finsupp.mapRange.linearMap (π e)
  have hpart : ∑ e ∈ T, part e z = z := by
    refine Finsupp.ext fun l => ?_
    simp only [Finsupp.finsetSum_apply, part, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_apply]
    by_cases hl : l ∈ z.support
    · rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem (fun l => E (z l)) hl)
        fun e _ he => hE (z l) e he]
      exact hEsum (z l)
    · simp [Finsupp.notMem_support_iff.1 hl]
  have hcomm : ∀ e (y : List P →₀ B),
      listDiff (R := R) (part e y) = part e (listDiff (R := R) y) := fun e y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => simp only [map_add, h, h']
    | single l b =>
      induction l generalizing b with
      | nil => simp [part, diffOne]
      | cons a l ih =>
        have hc : ∀ y : List P →₀ B,
            part e (consPoint (R := R) a y) = consPoint (R := R) a (part e y) := fun y => by
          induction y using Finsupp.induction_linear with
          | zero => simp
          | add y y' h h' => simp only [map_add, h, h']
          | single l b => simp [part]
        simp only [part, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
          listDiff_single] at ih hc ⊢
        simp only [diffOne, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
        rw [Finsupp.mapRange_sub (map_sub (π e)), Finsupp.mapRange_single, hc, ← ih]
  refine ⟨∑ e ∈ T, contract (R := R) (g e) (s e) (part e z), Submodule.sum_mem _ fun e _ => ?_, ?_⟩
  · rw [← Finsupp.sum_single (part e z), Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun l hl => ?_
    simp only [part, Finsupp.mapRange.linearMap_apply, Finsupp.mem_support_iff,
      Finsupp.mapRange_apply] at hl ⊢
    have hzl := (mem_admissible V).1 hz l
    unfold allowed at hzl
    split_ifs at hzl with hcond
    · refine contract_single_mem V (hg e) (hgid e) (hgs e) hcond.1 hcond.2 (fun a ha => ?_)
        (htop e _)
      match l, ha, hzl with
      | a' :: l', ha, hzl =>
        obtain rfl : a' = a := by simpa using ha
        exact hV e a' _ hzl
    · exact absurd (by rw [(Submodule.mem_bot R).1 hzl, map_zero]) hl
  · conv_rhs => rw [← hpart]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := listDiff_contract (R := R) (g e) (s e) (part e z)
    rwa [hcomm e z, hd, map_zero, map_zero, add_zero] at this

end FieldTheoryResults.BlobGluing.ListChains

end
