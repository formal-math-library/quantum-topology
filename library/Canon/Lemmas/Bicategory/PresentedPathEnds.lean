/-
The operators of path models keep the ends of paths.
-/
import Canon.Lemmas.Bicategory.PresentedPathModel

/-!
# The ends of paths in path models

The local operators of a path model keep the first and the last label of a path, so the operators of
all combinations of diagrams do.

* `PresentedBicategory.pathOp_mem_ends`: the ends of paths are kept.
-/

universe u₁ u₂ u₃ u₄ u₅ u₆

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₅} {k : Type u₄} [CommRing k]
  {K : Type u₆} [CommRing K] [Algebra k K] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {ok : X → Λ → Prop} {step : L → Λ → Λ → Prop} {loc : G → List Λ → (List Λ →₀ K)}

/-- **The ends of paths are kept** by the operators of combinations of diagrams. -/
theorem pathOp_mem_ends (hstep : ∀ l a c d, step l c d → ok a d → ok (act l a) c)
    (hloc : ∀ g t, IsPath ok step (reg g) (dom g) t → loc g t ∈ Finsupp.supported K K
      {t' | IsChain step (cod g) t' ∧ t'.head? = t.head? ∧ t'.getLast? = t.getLast?})
    {a : X} {x y : List L} {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y)
    {b c : Option Λ} {v : List Λ →₀ K} (hv : v ∈ Finsupp.supported K K
      {s | IsPath ok step a x s ∧ s.head? = b ∧ s.getLast? = c}) :
    pathOp k loc m v ∈ Finsupp.supported K K
      {s | IsPath ok step a y s ∧ s.head? = b ∧ s.getLast? = c} := by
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
      obtain ⟨hs, rfl, rfl⟩ := hs
      obtain ⟨pre, m, post, rfl, hpre, hpost, hm, hrep⟩ := hs.exists_context hstep
      rw [pathOp_ι, labelOp_single_context loc _ hpre hpost]
      rw [← h1] at hm
      refine map_mem_of_forall_single (embed K pre post) (fun t ht => ?_) (hloc _ _ hm)
      rw [embed_single]
      exact Finsupp.single_mem_supported K 1 ⟨hrep _ t ht.1 ht.2.1 ht.2.2, by
        simp only [List.head?_append, ht.2.1], by simp only [List.getLast?_append, ht.2.2]⟩
  | zero => simp
  | add m n _ _ ihm ihn =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ihm hv) (ihn hv)
  | smul c m _ ihm =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_of_tower_mem _ _ (ihm hv)

end PresentedBicategory
