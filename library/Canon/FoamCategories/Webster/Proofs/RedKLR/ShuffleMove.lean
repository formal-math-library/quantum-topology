import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleIndependence
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleSpanning
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Moves of juxtaposed diagrams

An element `ψ` of a KLR algebra moves diagrams between two tops `e'` and `e` above a colour
sequence when, modulo what is killed on either side, putting `ψ` over the diagrams below `e'`
gives exactly those below `e`. As the words of the shuffles are a basis over juxtapositions, moves
of two parts give a move of their juxtaposition.

## Main definitions

* `FloerLinks.Webster.RedKLR.IsMove`: putting an element over diagrams is bijective modulo
  what is killed.
* `FloerLinks.Webster.RedKLR.juxtaposeKilled`: what is killed below two juxtaposed parts.

## Main results

* `FloerLinks.Webster.RedKLR.IsMove.juxtapose`: moves of the parts give a move of the whole.
* `FloerLinks.Webster.RedKLR.IsMove.sup`: a two-sided span may be killed in addition.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {μ ν ν' : I →₀ ℕ}

/-- Putting `ψ` over the diagrams from `s` up to `e'` is, modulo `X'` and `X`, bijective onto
those from `s` up to `e`. -/
structure IsMove (e e' ψ : KLRAlgebra P μ) (X X' : Submodule k (KLRAlgebra P μ)) (s : Seq μ) :
    Prop where
  /-- Every diagram below `e` comes from one below `e'`. -/
  exists_pre : ∀ z, ∃ z',
    e * z * Canon.KLR.e P s - ψ * (e' * z' * Canon.KLR.e P s) ∈ X
  /-- Only what is killed goes to what is killed. -/
  mem_of_mem : ∀ z, ψ * (e' * z * Canon.KLR.e P s) ∈ X → e' * z * Canon.KLR.e P s ∈ X'

/-- The span of the combinations below two juxtaposed parts whose coefficients are killed in one
of the parts. -/
def juxtaposeKilled (X : Submodule k (KLRAlgebra P ν)) (Y : Submodule k (KLRAlgebra P ν')) :
    Submodule k (KLRAlgebra P (ν + ν')) :=
  Submodule.span k
    {y | ∃ c r, TensorProduct.map X.mkQ Y.mkQ c = 0 ∧ y = juxtapose P ν ν' c * r}

/-- Over a field a linear map that kills the kernel of another factors through it. -/
theorem exists_comp_eq {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (G : U →ₗ[k] V) (H : U →ₗ[k] W)
    (h : ∀ u, G u = 0 → H u = 0) : ∃ L : V →ₗ[k] W, L ∘ₗ G = H := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    ((LinearMap.ker G).liftQ H (fun u hu => LinearMap.mem_ker.2 (h u hu)) ∘ₗ
      G.quotKerEquivRange.symm.toLinearMap)
  refine ⟨L, LinearMap.ext fun u => ?_⟩
  exact (LinearMap.congr_fun hL ⟨G u, u, rfl⟩).trans
    (congrArg _ (LinearMap.quotKerEquivRange_symm_apply_image G u _))

section Killed

variable (X : Submodule k (KLRAlgebra P ν)) (Y : Submodule k (KLRAlgebra P ν'))

/-- The span is stable on the right. -/
theorem mul_mem_juxtaposeKilled {y : KLRAlgebra P (ν + ν')} (h : y ∈ juxtaposeKilled X Y)
    (r : KLRAlgebra P (ν + ν')) : y * r ∈ juxtaposeKilled X Y := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, r', hc, rfl⟩ := hy
    exact Submodule.subset_span ⟨c, r' * r, hc, mul_assoc _ _ _⟩
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul a y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy

variable {X Y}

/-- If what is killed in the parts is stable on the right, so is what is killed in one of them. -/
theorem map_mkQ_mul_eq_zero (hX : ∀ x ∈ X, ∀ a, x * a ∈ X) (hY : ∀ y ∈ Y, ∀ b, y * b ∈ Y)
    {c : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'} (hc : TensorProduct.map X.mkQ Y.mkQ c = 0)
    (d : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') :
    TensorProduct.map X.mkQ Y.mkQ (c * d) = 0 := by
  induction d using TensorProduct.induction_on with
  | zero => simp
  | add d d' hd hd' => rw [mul_add, map_add, hd, hd', add_zero]
  | tmul a b =>
    have key : TensorProduct.map X.mkQ Y.mkQ ∘ₗ LinearMap.mulRight k (a ⊗ₜ b) =
        TensorProduct.map (X.mapQ X (LinearMap.mulRight k a) fun x hx => hX x hx a)
            (Y.mapQ Y (LinearMap.mulRight k b) fun y hy => hY y hy b) ∘ₗ
          TensorProduct.map X.mkQ Y.mkQ :=
      TensorProduct.ext' fun x y => by
        simp [Algebra.TensorProduct.tmul_mul_tmul]; rfl
    have h := LinearMap.congr_fun key c
    simpa [hc] using h

variable (s : Seq (ν + ν'))

open scoped Classical in
/-- An element killed below two juxtaposed parts has killed coefficients at all shuffles. -/
theorem map_mkQ_eq_zero_of_mem (hX : ∀ x ∈ X, ∀ a, x * a ∈ X) (hY : ∀ y ∈ Y, ∀ b, y * b ∈ Y)
    (c : Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν')
    (h : ∑ f, Canon.KLR.juxtapose P ν ν' (c f * e P f.leftSeq ⊗ₜ e P f.rightSeq) *
      (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s) ∈ juxtaposeKilled X Y)
    (f : Shuffle ν ν' s) :
    TensorProduct.map X.mkQ Y.mkQ (c f * e P f.leftSeq ⊗ₜ e P f.rightSeq) = 0 := by
  let S : KLRAlgebra P (ν + ν') → Prop := fun y =>
    ∃ d : Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν',
      (∀ g, TensorProduct.map X.mkQ Y.mkQ (d g * e P g.leftSeq ⊗ₜ e P g.rightSeq) = 0) ∧
      y * e P s = ∑ g, Canon.KLR.juxtapose P ν ν' (d g * e P g.leftSeq ⊗ₜ e P g.rightSeq) *
        (crossingWord P (ν + ν') (shuffleLetters 0 g.1) * e P s)
  have hS : ∀ y ∈ juxtaposeKilled X Y, S y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, r, hj, rfl⟩ := hy
      obtain ⟨d, hd⟩ := exists_shuffle_sum (P := P) s r
      refine ⟨fun g => j * d g, fun g => ?_, ?_⟩
      · rw [mul_assoc]
        exact map_mkQ_mul_eq_zero hX hY hj _
      · have hu : Canon.KLR.juxtapose P ν ν' j * concatUnit P ν ν' =
            Canon.KLR.juxtapose P ν ν' j := juxtapose_mul_concatUnit j
        calc Canon.KLR.juxtapose P ν ν' j * r * e P s
            = Canon.KLR.juxtapose P ν ν' j * (concatUnit P ν ν' * r * e P s) := by
              simp only [← mul_assoc, hu]
          _ = _ := by
              rw [hd, Finset.mul_sum]
              exact Finset.sum_congr rfl fun g _ => by simp only [map_mul, mul_assoc]
    | zero => exact ⟨0, by simp, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨d, hd, hd'⟩ := hy
      obtain ⟨d₂, hd₂, hd₂'⟩ := hz
      exact ⟨d + d₂, fun g => by simp [add_mul, hd g, hd₂ g],
        by simp [add_mul, hd', hd₂', Finset.sum_add_distrib]⟩
    | smul a y _ hy =>
      obtain ⟨d, hd, hd'⟩ := hy
      exact ⟨a • d, fun g => by simp [hd g],
        by simp [hd', Finset.smul_sum]⟩
  obtain ⟨d, hd, hd'⟩ := hS _ h
  have hy : (∑ g, Canon.KLR.juxtapose P ν ν' (c g * e P g.leftSeq ⊗ₜ e P g.rightSeq) *
      (crossingWord P (ν + ν') (shuffleLetters 0 g.1) * e P s)) * e P s =
      ∑ g, Canon.KLR.juxtapose P ν ν' (c g * e P g.leftSeq ⊗ₜ e P g.rightSeq) *
        (crossingWord P (ν + ν') (shuffleLetters 0 g.1) * e P s) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by rw [mul_assoc, mul_assoc, e_mul_self]
  have h0 := eq_zero_of_sum_shuffle_eq_zero (P := P) s (c - d) (by
    simp only [Pi.sub_apply, sub_mul, map_sub, Finset.sum_sub_distrib]
    rw [← hd', hy, sub_self]) f
  rw [Pi.sub_apply, sub_mul, sub_eq_zero] at h0
  rw [h0]
  exact hd f

end Killed

section Juxtapose

variable {X X' : Submodule k (KLRAlgebra P ν)} {Y Y' : Submodule k (KLRAlgebra P ν')}
  {a a' ψ : KLRAlgebra P ν} {b b' φ : KLRAlgebra P ν'} {s : Seq (ν + ν')}

open scoped Classical in
/-- Moves of the parts over the colours of every shuffle give a move of the juxtaposition. -/
theorem IsMove.juxtapose (hX : ∀ x ∈ X, ∀ r, x * r ∈ X) (hY : ∀ y ∈ Y, ∀ r, y * r ∈ Y)
    (hA : ∀ f : Shuffle ν ν' s, IsMove a a' ψ X X' f.leftSeq)
    (hB : ∀ f : Shuffle ν ν' s, IsMove b b' φ Y Y' f.rightSeq) :
    IsMove (Canon.KLR.juxtapose P ν ν' (a ⊗ₜ b)) (Canon.KLR.juxtapose P ν ν' (a' ⊗ₜ b'))
      (Canon.KLR.juxtapose P ν ν' (ψ ⊗ₜ φ)) (juxtaposeKilled X Y) (juxtaposeKilled X' Y') s := by
  have hexp : ∀ (m : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') (z : KLRAlgebra P (ν + ν'))
      (c : Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'),
      concatUnit P ν ν' * z * e P s = ∑ f, Canon.KLR.juxtapose P ν ν'
        (c f * e P f.leftSeq ⊗ₜ e P f.rightSeq) *
          (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s) →
      Canon.KLR.juxtapose P ν ν' m * z * e P s = ∑ f, Canon.KLR.juxtapose P ν ν'
        (m * c f * e P f.leftSeq ⊗ₜ e P f.rightSeq) *
          (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s) := by
    intro m z c hc
    calc Canon.KLR.juxtapose P ν ν' m * z * e P s
        = Canon.KLR.juxtapose P ν ν' m * (concatUnit P ν ν' * z * e P s) := by
          simp only [← mul_assoc, juxtapose_mul_concatUnit]
      _ = _ := by
          rw [hc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by simp only [map_mul, mul_assoc]
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · obtain ⟨c, hc⟩ := exists_shuffle_sum (P := P) s z
    have key : ∀ (f : Shuffle ν ν' s) (d : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'), ∃ d',
        TensorProduct.map X.mkQ Y.mkQ (a ⊗ₜ b * d * e P f.leftSeq ⊗ₜ e P f.rightSeq) =
          TensorProduct.map X.mkQ Y.mkQ
            (ψ ⊗ₜ φ * (a' ⊗ₜ b' * d' * e P f.leftSeq ⊗ₜ e P f.rightSeq)) := by
      intro f d
      induction d using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul u v =>
        obtain ⟨u', hu⟩ := (hA f).exists_pre u
        obtain ⟨v', hv⟩ := (hB f).exists_pre v
        refine ⟨u' ⊗ₜ v', ?_⟩
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          Submodule.mkQ_apply]
        rw [(Submodule.Quotient.eq X).2 hu, (Submodule.Quotient.eq Y).2 hv]
      | add d₁ d₂ h₁ h₂ =>
        obtain ⟨d₁', h₁⟩ := h₁
        obtain ⟨d₂', h₂⟩ := h₂
        exact ⟨d₁' + d₂', by simp only [mul_add, add_mul, map_add, h₁, h₂]⟩
    choose d hd using fun f => key f (c f)
    refine ⟨∑ f, Canon.KLR.juxtapose P ν ν' (d f * e P f.leftSeq ⊗ₜ e P f.rightSeq) *
      (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s), ?_⟩
    rw [hexp _ z c hc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun f _ => Submodule.subset_span
      ⟨a ⊗ₜ b * c f * e P f.leftSeq ⊗ₜ e P f.rightSeq -
        ψ ⊗ₜ φ * (a' ⊗ₜ b' * d f * e P f.leftSeq ⊗ₜ e P f.rightSeq),
        crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s, ?_, ?_⟩
    · rw [map_sub, hd f, sub_self]
    · simp only [map_sub, sub_mul, map_mul, mul_assoc, e_mul_self]
  · obtain ⟨c, hc⟩ := exists_shuffle_sum (P := P) s z
    rw [hexp _ z c hc] at hz ⊢
    refine Submodule.sum_mem _ fun f _ => Submodule.subset_span ⟨_, _, ?_, rfl⟩
    have h0 : TensorProduct.map X.mkQ Y.mkQ
        (ψ ⊗ₜ φ * (a' ⊗ₜ b' * c f * e P f.leftSeq ⊗ₜ e P f.rightSeq)) = 0 := by
      rw [← mul_assoc, ← mul_assoc]
      refine map_mkQ_eq_zero_of_mem s hX hY (fun g => ψ ⊗ₜ φ * (a' ⊗ₜ b') * c g) ?_ f
      rw [Finset.mul_sum] at hz
      convert hz using 1
      exact Finset.sum_congr rfl fun g _ => by simp only [map_mul, mul_assoc]
    let G : KLRAlgebra P ν →ₗ[k] KLRAlgebra P ν :=
      LinearMap.mulRight k (e P f.leftSeq) ∘ₗ LinearMap.mulLeft k a'
    let H : KLRAlgebra P ν' →ₗ[k] KLRAlgebra P ν' :=
      LinearMap.mulRight k (e P f.rightSeq) ∘ₗ LinearMap.mulLeft k b'
    obtain ⟨LA, hLA⟩ := exists_comp_eq (X.mkQ ∘ₗ LinearMap.mulLeft k ψ ∘ₗ G) (X'.mkQ ∘ₗ G)
      fun u hu => (Submodule.Quotient.mk_eq_zero X').2
        ((hA f).mem_of_mem u ((Submodule.Quotient.mk_eq_zero X).1 hu))
    obtain ⟨LB, hLB⟩ := exists_comp_eq (Y.mkQ ∘ₗ LinearMap.mulLeft k φ ∘ₗ H) (Y'.mkQ ∘ₗ H)
      fun u hu => (Submodule.Quotient.mk_eq_zero Y').2
        ((hB f).mem_of_mem u ((Submodule.Quotient.mk_eq_zero Y).1 hu))
    have key : ∀ d : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν',
        TensorProduct.map X'.mkQ Y'.mkQ (a' ⊗ₜ b' * d * e P f.leftSeq ⊗ₜ e P f.rightSeq) =
          TensorProduct.map LA LB (TensorProduct.map X.mkQ Y.mkQ
            (ψ ⊗ₜ φ * (a' ⊗ₜ b' * d * e P f.leftSeq ⊗ₜ e P f.rightSeq))) := by
      intro d
      induction d using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul]
        exact congrArg₂ _ (LinearMap.congr_fun hLA u).symm (LinearMap.congr_fun hLB v).symm
      | add d₁ d₂ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
    rw [key, h0, map_zero]

end Juxtapose

section Further

variable {e₀ e₀' ψ : KLRAlgebra P μ} {X X' : Submodule k (KLRAlgebra P μ)} {s : Seq μ}

/-- A two-sided span of elements with tops at which the move holds may be killed in addition. -/
theorem IsMove.sup (hX : ∀ x ∈ X, ∀ r, x * r ∈ X) (hs : IsMove e₀ e₀' ψ X X' s)
    (G : Set (KLRAlgebra P μ))
    (hG : ∀ g ∈ G, ∃ t : Seq μ, IsMove e₀ e₀' ψ X X' t ∧ e P t * g = g) :
    IsMove e₀ e₀' ψ (X ⊔ Submodule.span k {y | ∃ r, ∃ g ∈ G, ∃ r', y = e₀ * r * g * r' * e P s})
      (X' ⊔ Submodule.span k {y | ∃ r, ∃ g ∈ G, ∃ r', y = e₀' * r * g * r' * e P s}) s := by
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · obtain ⟨z', hz'⟩ := hs.exists_pre z
    exact ⟨z', Submodule.mem_sup_left hz'⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hz
  obtain ⟨v, hv, hv', hyv⟩ : ∃ v,
      v ∈ Submodule.span k {y | ∃ r, ∃ g ∈ G, ∃ r', y = e₀' * r * g * r' * e P s} ∧
      (∃ u, v = e₀' * u * e P s) ∧ y - ψ * v ∈ X := by
    clear hxy hz
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, g, hg, r', rfl⟩ := hy
      obtain ⟨t, ht, htg⟩ := hG g hg
      obtain ⟨u, hu⟩ := ht.exists_pre r
      refine ⟨e₀' * (u * e P t) * g * r' * e P s, Submodule.subset_span ⟨_, g, hg, r', rfl⟩,
        ⟨u * e P t * g * r', by simp only [mul_assoc]⟩, ?_⟩
      have h := hX _ hu (g * r' * e P s)
      rw [sub_mul] at h
      simpa only [mul_assoc, ← mul_assoc (e P t) g, htg] using h
    | zero => exact ⟨0, Submodule.zero_mem _, ⟨0, by simp⟩, by simp⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, m₁, ⟨u₁, e₁⟩, d₁⟩ := h₁
      obtain ⟨v₂, m₂, ⟨u₂, e₂⟩, d₂⟩ := h₂
      exact ⟨v₁ + v₂, add_mem m₁ m₂, ⟨u₁ + u₂, by rw [e₁, e₂, mul_add, add_mul]⟩, by
        rw [mul_add, add_sub_add_comm]; exact add_mem d₁ d₂⟩
    | smul c y _ h =>
      obtain ⟨v, m, ⟨u, e⟩, d⟩ := h
      exact ⟨c • v, Submodule.smul_mem _ c m, ⟨c • u, by rw [e, mul_smul_comm, smul_mul_assoc]⟩,
        by rw [mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ c d⟩
  obtain ⟨u, rfl⟩ := hv'
  have h := hs.mem_of_mem (z - u) (by
    rw [mul_sub, sub_mul, mul_sub, ← hxy, add_sub_assoc]
    exact add_mem hx hyv)
  rw [mul_sub, sub_mul] at h
  rw [← sub_add_cancel (e₀' * z * e P s) (e₀' * u * e P s)]
  exact add_mem (Submodule.mem_sup_left h) (Submodule.mem_sup_right hv)

end Further

end FloerLinks.Webster.RedKLR

end
