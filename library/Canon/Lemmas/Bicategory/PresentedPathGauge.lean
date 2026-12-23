/-
Path models that differ by weights of the coloured letters.
-/
import Canon.Lemmas.Bicategory.PresentedPathModel

/-!
# Changing the weights of a path model

Let every letter of a word have a weight that depends on the labels on its two sides, and let the
weight of a chain be the product of the weights of its letters. If two systems of local operators
differ by these weights, then so do the operators of all spans of diagrams, as the weights outside
a generator do not change. So with weights that are not zero both vanish on the same paths.

* `PresentedBicategory.chainWeight`, `PresentedBicategory.scale`: the weight of a chain and the
  operator that multiplies every chain by its weight.
* `PresentedBicategory.scale_pathOp`: the comparison.
* `PresentedBicategory.pathOp_eq_zero_iff_of_scale`: both vanish on the same paths.
-/

universe u₁ u₂ u₃ u₄ u₅ u₆

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₅} {k : Type u₄} [CommRing k]
  {K : Type u₆} [CommRing K]

section Weight

variable (wt : L → Λ → Λ → K)

/-- The weight of a chain of a word: the product of the weights of the letters between their two
labels. -/
def chainWeight : List L → List Λ → K
  | l :: w, c :: d :: s => wt l c d * chainWeight w (d :: s)
  | _, _ => 1

/-- The weight of a chain of a concatenation is the product of those of its parts. -/
theorem chainWeight_append {u w : List L} {A : List Λ} (hA : A.length = u.length) (c : Λ)
    (B : List Λ) :
    chainWeight wt (u ++ w) (A ++ c :: B) =
      chainWeight wt u (A ++ [c]) * chainWeight wt w (c :: B) := by
  induction u generalizing A with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 hA
    simp [chainWeight]
  | cons l u ih =>
    obtain ⟨a, A, rfl⟩ := List.exists_of_length_succ A hA
    have hA' : A.length = u.length := by simpa using hA
    cases A with
    | nil =>
      have h := ih hA'
      simp only [List.nil_append] at h
      simp [chainWeight, h]
    | cons b A =>
      have h := ih hA'
      simp only [List.cons_append] at h
      simp [chainWeight, h, mul_assoc]

/-- Replacing the middle part of a chain by one with the same ends multiplies its weight by the
quotient of those of the two parts. -/
theorem exists_chainWeight_context {u v : List L} {pre post : List Λ} (hpre : pre.length = u.length)
    (c d : Λ) : ∃ r : K, ∀ (x : List L) (m : List Λ), m.length = x.length + 1 →
      m.head? = some c → m.getLast? = some d →
        chainWeight wt (u ++ x ++ v) (pre ++ m ++ post) = r * chainWeight wt x m := by
  refine ⟨chainWeight wt u (pre ++ [c]) * chainWeight wt v (d :: post), fun x m hm hc hd => ?_⟩
  obtain ⟨B, rfl⟩ : ∃ B, m = c :: B := by
    cases m with
    | nil => simp at hc
    | cons a B => exact ⟨B, by simpa using hc⟩
  obtain ⟨A, hA⟩ : ∃ A, c :: B = A ++ [d] := by
    rcases List.eq_nil_or_concat (c :: B) with h | ⟨A, d', h⟩
    · simp at h
    · rw [h, List.concat_eq_append, List.getLast?_concat, Option.some.injEq] at hd
      exact ⟨A, by rw [h, hd, List.concat_eq_append]⟩
  have hAx : A.length = x.length := by
    have := congrArg List.length hA
    simp only [List.length_cons, List.length_append, List.length_nil] at this hm
    omega
  have e : pre ++ c :: B ++ post = pre ++ c :: (B ++ post) := by simp
  have e' : c :: (B ++ post) = A ++ d :: post := by
    rw [← List.cons_append, hA, List.append_assoc, List.singleton_append]
  rw [e, List.append_assoc, chainWeight_append wt hpre, e', chainWeight_append wt hAx, ← hA]
  ring

/-- The weight of a chain is not zero when those of its letters are not. -/
theorem chainWeight_ne_zero [NoZeroDivisors K] [Nontrivial K] {wt : L → Λ → Λ → K}
    {step : L → Λ → Λ → Prop} (h : ∀ l c d, step l c d → wt l c d ≠ 0) {w : List L} {s : List Λ}
    (hs : IsChain step w s) : chainWeight wt w s ≠ 0 := by
  induction w generalizing s with
  | nil => simp [chainWeight]
  | cons l w ih =>
    obtain ⟨c, d, s', rfl, h', hs'⟩ := hs
    exact mul_ne_zero (h _ _ _ h') (ih hs')

/-- Multiplying every chain of a word by its weight. -/
noncomputable def scale (w : List L) : (List Λ →₀ K) →ₗ[K] (List Λ →₀ K) :=
  Finsupp.lift (List Λ →₀ K) K (List Λ) fun s => chainWeight wt w s • Finsupp.single s 1

/-- The scaling of one chain. -/
@[simp]
theorem scale_single (w : List L) (s : List Λ) :
    scale wt w (Finsupp.single s 1) = chainWeight wt w s • Finsupp.single s 1 := by
  simp [scale]

/-- The coefficients after scaling. -/
theorem scale_apply (w : List L) (v : List Λ →₀ K) (s : List Λ) :
    scale wt w v s = chainWeight wt w s * v s := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' h h' => rw [map_add, Finsupp.add_apply, h, h', Finsupp.add_apply, mul_add]
  | single t r =>
    rw [← Finsupp.smul_single_one t r, map_smul, scale_single, Finsupp.smul_apply,
      Finsupp.smul_apply, Finsupp.smul_apply]
    rcases eq_or_ne t s with rfl | h
    · simp [mul_comm]
    · simp [Finsupp.single_eq_of_ne h.symm]

end Weight

section Compare

variable [Algebra k K] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {ok : X → Λ → Prop} {step : L → Λ → Λ → Prop} {loc loc' : G → List Λ → (List Λ →₀ K)}
  {wt : L → Λ → Λ → K}

variable (hstep : ∀ l a c d, step l c d → ok a d → ok (act l a) c)
  (hloc : ∀ g t, IsPath ok step (reg g) (dom g) t →
    loc g t ∈ Finsupp.supported K K
      {t' | IsChain step (cod g) t' ∧ t'.head? = t.head? ∧ t'.getLast? = t.getLast?})
  (hwt : ∀ g t, IsPath ok step (reg g) (dom g) t →
    scale wt (cod g) (loc g t) = chainWeight wt (dom g) t • loc' g t)
include hstep hloc hwt

omit [CommRing k] [Algebra k K] in
/-- The comparison for one layer. -/
theorem scale_labelOp {a : X} {l : Layer L G} (h1 : reg l.2.1 = wordAct act l.2.2 a)
    {s : List Λ} (hs : IsPath ok step a (l.1 ++ dom l.2.1 ++ l.2.2) s) :
    scale wt (l.1 ++ cod l.2.1 ++ l.2.2)
        (labelOp loc l.1.length l.2.2.length l.2.1 (Finsupp.single s 1)) =
      labelOp loc' l.1.length l.2.2.length l.2.1
        (scale wt (l.1 ++ dom l.2.1 ++ l.2.2) (Finsupp.single s 1)) := by
  obtain ⟨pre, m, post, rfl, hpre, hpost, hm, -⟩ := hs.exists_context hstep
  rw [← h1] at hm
  obtain ⟨c, t, rfl⟩ := hm.1.exists_cons
  obtain ⟨d, hd, -⟩ := hm.2
  obtain ⟨r, hr⟩ := exists_chainWeight_context wt (v := l.2.2) (post := post) hpre c d
  rw [scale_single, map_smul, labelOp_single_context loc _ hpre hpost,
    labelOp_single_context loc' _ hpre hpost, hr _ _ hm.1.length_eq rfl hd, mul_smul, ← map_smul,
    ← hwt _ _ hm, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.smul_apply]
  refine map_eq_of_forall_single _ _ (fun t' ht' => ?_) (hloc _ _ hm)
  rw [LinearMap.comp_apply, embed_single, scale_single, LinearMap.smul_apply,
    LinearMap.comp_apply, scale_single, map_smul, embed_single, smul_smul,
    hr _ _ ht'.1.length_eq (ht'.2.1.trans rfl) (ht'.2.2.trans hd)]

/-- **Changing the weights.** The operators of a span of diagrams in the two models differ by the
weights of the chains before and after. -/
theorem scale_pathOp {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) {v : List Λ →₀ K}
    (hv : v ∈ Finsupp.supported K K {s | IsPath ok step a x s}) :
    scale wt y (pathOp k loc m v) = pathOp k loc' m (scale wt x v) := by
  induction hm using Submodule.span_induction generalizing v with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x v with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simp
    | cons l d ih =>
      obtain ⟨h1, h2, rfl, h4⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons, pathOp_mul, pathOp_mul, LinearMap.comp_apply,
        LinearMap.comp_apply, ih (map_mem_of_forall_single _ (fun s hs => ?_) hv) h4]
      · congr 1
        rw [pathOp_ι, pathOp_ι, ← LinearMap.comp_apply, ← LinearMap.comp_apply]
        refine map_eq_of_forall_single _ _ (fun s hs => ?_) hv
        exact scale_labelOp hstep hloc hwt h1 hs
      · rw [pathOp_ι]
        exact labelOp_mem_paths hstep hloc h1 hs
  | zero => simp
  | add m n _ _ ihm ihn =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ihm hv, ihn hv]
  | smul c m _ ihm =>
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ← ihm hv,
      LinearMap.map_smul_of_tower]

variable [NoZeroDivisors K] [Nontrivial K] (hne : ∀ l c d, step l c d → wt l c d ≠ 0)
include hne

/-- With weights that are not zero the operators of a span of diagrams in the two models vanish on
the same paths. -/
theorem pathOp_eq_zero_iff_of_scale {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) {s : List Λ} (hs : IsPath ok step a x s) :
    pathOp k loc' m (Finsupp.single s 1) = 0 ↔ pathOp k loc m (Finsupp.single s 1) = 0 := by
  have hw := chainWeight_ne_zero hne hs.1
  have hmem := Finsupp.single_mem_supported K (1 : K)
    (show s ∈ {s | IsPath ok step a x s} from hs)
  have e := scale_pathOp (k := k) hstep hloc hwt hm hmem
  rw [scale_single, map_smul] at e
  constructor
  · intro h
    rw [h, smul_zero] at e
    ext t
    by_cases ht : IsPath ok step a y t
    · have h' := DFunLike.congr_fun e t
      rw [scale_apply, Finsupp.zero_apply] at h'
      exact (mul_eq_zero.1 h').resolve_left (chainWeight_ne_zero hne ht.1)
    · exact Finsupp.notMem_support_iff.1 fun h' =>
        ht ((Finsupp.mem_supported K _).1 (pathOp_mem_paths hstep hloc hm hmem) h')
  · intro h
    rw [h, map_zero] at e
    ext t
    have h' := DFunLike.congr_fun e t
    rw [Finsupp.zero_apply, Finsupp.smul_apply, smul_eq_mul] at h'
    exact (mul_eq_zero.1 h'.symm).resolve_left hw

end Compare

end PresentedBicategory
