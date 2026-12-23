/-
Transport of orientations along a path of products of operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SignAlgebra
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TransportHomotopy
import Canon.Lemmas.InstantonFloer.ComplexAppend

/-!
# Signs of products

Two framings of operators, side by side, frame the product of the operators.  If the second operator
has index zero, unknowns and equations added to the first framing pass the second one without a
sign, so relative signs multiply for framings of all levels.  Hence the signs of transport along two
paths of operators multiply.

## Main results

* `FloerAnalysis.Orientation.isComplexFraming_prod`: complex framings side by side.
* `FloerAnalysis.Orientation.relSign_prod`: the relative sign of a product is the product.
* `FloerAnalysis.Orientation.transportSign_prod`: signs of transport multiply.
-/

open Set SingularInstanton
open FarTopology.InstantonClosed (IsContinuousFraming isFraming_append_prod relSign_append_prod
  solve_append_prod)

noncomputable section

namespace FloerAnalysis.Orientation

variable {U U' T T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T']

/-- A border of a map of the first factor, for a product. -/
def inlBorder (f : Border U T) : Border (U × U') (T × T') :=
  ⟨f.m, f.n, fun j => (f.ψ j, 0), fun p => f.Q p.1, f.M⟩

/-- A border of a map of the second factor, for a product. -/
def inrBorder (f : Border U' T') : Border (U × U') (T × T') :=
  ⟨f.m, f.n, fun j => (0, f.ψ j), fun p => f.Q p.2, f.M⟩

/-- The forms on a product: the forms of both factors. -/
def prodForms (Q0 : Set (U → ℝ)) (Q0' : Set (U' → ℝ)) : Set (U × U' → ℝ) :=
  (fun q p => q p.1) '' Q0 ∪ (fun q p => q p.2) '' Q0'

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U'] [Module ℝ T] [Module ℝ T'] in
/-- Unknowns added to a border of the first factor. -/
theorem inlBorder_stabilise (f : Border U T) (a : ℕ) :
    (inlBorder (stabilise f a) : Border (U × U') (T × T')) = stabilise (inlBorder f) a := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have h : (fun j => (Fin.append ψ (0 : Fin a → T) j, (0 : T'))) =
      Fin.append (fun j => (ψ j, 0)) 0 := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  show (⟨m + a, n + a, fun j => (Fin.append ψ (0 : Fin a → T) j, (0 : T')), _, _⟩ :
    Border (U × U') (T × T')) = _
  rw [h]
  rfl

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U'] [Module ℝ T] [Module ℝ T'] in
/-- Unknowns added to a border of the second factor. -/
theorem inrBorder_stabilise (f : Border U' T') (a : ℕ) :
    (inrBorder (stabilise f a) : Border (U × U') (T × T')) = stabilise (inrBorder f) a := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have h : (fun j => ((0 : T), Fin.append ψ (0 : Fin a → T') j)) =
      Fin.append (fun j => (0, ψ j)) 0 := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  show (⟨m + a, n + a, fun j => ((0 : T), Fin.append ψ (0 : Fin a → T') j), _, _⟩ :
    Border (U × U') (T × T')) = _
  rw [h]
  rfl

section Level

variable {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}
  {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {Q0' : Set (U' → ℝ)} {D' : U' → T'}

/-- The product of two linear maps is linear. -/
theorem isLinearMap_prod (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) :
    IsLinearMap ℝ fun p : (U0.prod U0' : Submodule ℝ (U × U')) =>
      (D (p : U × U').1, D' (p : U × U').2) := by
  refine ⟨fun p q => ?_, fun c p => ?_⟩
  · exact Prod.ext (hD.map_add ⟨_, p.2.1⟩ ⟨_, q.2.1⟩) (hD'.map_add ⟨_, p.2.2⟩ ⟨_, q.2.2⟩)
  · exact Prod.ext (hD.map_smul c ⟨_, p.2.1⟩) (hD'.map_smul c ⟨_, p.2.2⟩)

/-- A framing stays one when more forms are admitted. -/
theorem isFraming_univ {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) :
    f.IsFraming D U0 T0 univ :=
  ⟨hf.1, fun _ => trivial, hf.2.2⟩

/-- For framings the relative sign does not depend on the admitted forms. -/
theorem relSign_univ {f g : Border U T} (hf : f.IsFraming D U0 T0 Q0)
    (hg : g.IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 univ f g = relSign D (U0 : Set U) T0 Q0 f g := by
  simp [relSign, hf, hg, isFraming_univ hf, isFraming_univ hg]

/-- Two framings side by side frame the product. -/
theorem isFraming_prod {f : Border U T} {f' : Border U' T'} (hf : f.IsFraming D U0 T0 Q0)
    (hf' : f'.IsFraming D' U0' T0' Q0') :
    ((inlBorder f).append (inrBorder f')).IsFraming (fun p : U × U' => (D p.1, D' p.2))
      (U0.prod U0' : Set (U × U')) (T0.prod T0') (prodForms Q0 Q0') :=
  isFraming_append_prod hf hf'

/-- Complex framings side by side are a complex framing of the product. -/
theorem isComplexFraming_prod {J : U → U} {JT : T → T} {J' : U' → U'} {JT' : T' → T'}
    (h0 : JT 0 = 0) (h0' : JT' 0 = 0) {f : Border U T} {f' : Border U' T'}
    (hf : f.IsComplexFraming D J JT U0 T0 Q0) (hf' : f'.IsComplexFraming D' J' JT' U0' T0' Q0') :
    ((inlBorder f).append (inrBorder f')).IsComplexFraming (fun p : U × U' => (D p.1, D' p.2))
      (Prod.map J J') (Prod.map JT JT') (U0.prod U0' : Set (U × U')) (T0.prod T0')
      (prodForms Q0 Q0') := by
  obtain ⟨k, l, ψ, Q, N, rfl, hQ, hf⟩ := hf
  obtain ⟨k', l', ψ', Q', N', rfl, hQ', hf'⟩ := hf'
  have e : (inlBorder (.ofComplex JT k l ψ Q N) : Border (U × U') (T × T')) =
      .ofComplex (Prod.map JT JT') k l (fun j => (ψ j, 0)) (fun p => Q p.1) N :=
    Border.mk_eq_mk rfl rfl (fun j : Fin (k * 2) => by
      show (if (j.modNat : ℕ) = 0 then ψ j.divNat else JT (ψ j.divNat), (0 : T')) =
        if (j.modNat : ℕ) = 0 then (ψ j.divNat, 0) else (JT (ψ j.divNat), JT' 0)
      split_ifs <;> simp [h0']) (fun _ _ => rfl) fun _ _ => rfl
  have e' : (inrBorder (.ofComplex JT' k' l' ψ' Q' N') : Border (U × U') (T × T')) =
      .ofComplex (Prod.map JT JT') k' l' (fun j => (0, ψ' j)) (fun p => Q' p.2) N' :=
    Border.mk_eq_mk rfl rfl (fun j : Fin (k' * 2) => by
      show ((0 : T), if (j.modNat : ℕ) = 0 then ψ' j.divNat else JT' (ψ' j.divNat)) =
        if (j.modNat : ℕ) = 0 then (0, ψ' j.divNat) else (JT 0, JT' (ψ' j.divNat))
      split_ifs <;> simp [h0]) (fun _ _ => rfl) fun _ _ => rfl
  refine ⟨k + k', l + l', _, _, _, by rw [e, e', Border.append_ofComplex], fun u hu i => ?_,
    isFraming_prod hf hf'⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa using hQ _ hu.1 i
  · simpa using hQ' _ hu.2 i

/-- Unknowns and equations added to both borders of a product do not change the orientation, if the
second border has as many unknowns as equations. -/
theorem relSign_stabilise_prod (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) (h0 : (fun _ => (0 : ℝ)) ∈ Q0)
    (h0' : (fun _ => (0 : ℝ)) ∈ Q0') {f : Border U T} {f' : Border U' T'}
    (hf : f.IsFraming D U0 T0 Q0) (hf' : f'.IsFraming D' U0' T0' Q0') (hi : f'.m = f'.n)
    (a a' : ℕ) :
    relSign (fun p : U × U' => (D p.1, D' p.2)) (U0.prod U0' : Set (U × U')) (T0.prod T0')
      (prodForms Q0 Q0') ((inlBorder (stabilise f a)).append (inrBorder (stabilise f' a')))
      ((inlBorder f).append (inrBorder f')) = 1 := by
  have hlin := isLinearMap_prod hD hD'
  have hz : (fun _ => (0 : ℝ)) ∈ prodForms Q0 Q0' := .inl ⟨_, h0, rfl⟩
  have h1 := isFraming_prod hf hf'
  have h2 := isFraming_prod (isFraming_stabilise h0 hf a) hf'
  have h3 := isFraming_prod (isFraming_stabilise h0 hf a) (isFraming_stabilise h0' hf' a')
  have h4 := isFraming_stabilise hz h2 a'
  have e1 := FarTopology.InstantonClosed.relSign_append_assoc hlin h4
  have e2 := relSign_stabilise hlin hz h2 a'
  have e3 := relSign_stabilise_append hlin hz h1 a
  rw [← inlBorder_stabilise, Even.neg_one_pow ⟨a * f'.m, by
    show a * (f'.m + f'.n) = _
    rw [← hi]
    ring⟩] at e3
  rw [inrBorder_stabilise] at h3 ⊢
  rw [← relSign_trans hlin h3 h4 h1, ← relSign_trans hlin h4 h2 h1, relSign_comm hlin, e2, e3]
  exact (mul_one _).trans e1

/-- **The relative sign of a product**, for framings of all levels: it is the product of the
relative signs, if the second map has index zero. -/
theorem relSign_prod (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) {f g : Border U T} {f' g' : Border U' T'}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0)
    (hf' : f'.IsFraming D' U0' T0' Q0') (hg' : g'.IsFraming D' U0' T0' Q0') (hi : f'.m = f'.n) :
    relSign (fun p : U × U' => (D p.1, D' p.2)) (U0.prod U0' : Set (U × U')) (T0.prod T0')
        (prodForms Q0 Q0') ((inlBorder f).append (inrBorder f'))
        ((inlBorder g).append (inrBorder g')) =
      relSign D (U0 : Set U) T0 Q0 f g * relSign D' (U0' : Set U') T0' Q0' f' g' := by
  wlog h : (fun _ => (0 : ℝ)) ∈ Q0 ∧ (fun _ => (0 : ℝ)) ∈ Q0' generalizing Q0 Q0'
  · have h1 := relSign_univ hf hg
    have h2 := relSign_univ hf' hg'
    have h3 := relSign_univ (isFraming_prod hf hf') (isFraming_prod hg hg')
    have h4 := relSign_univ (isFraming_prod (isFraming_univ hf) (isFraming_univ hf'))
      (isFraming_prod (isFraming_univ hg) (isFraming_univ hg'))
    rw [← h1, ← h2, ← h3, h4]
    exact this (isFraming_univ hf) (isFraming_univ hg) (isFraming_univ hf') (isFraming_univ hg')
      ⟨trivial, trivial⟩
  have hi' : g'.m = g'.n := by
    have := hf'.index_eq hD' hg'
    omega
  have hlin := isLinearMap_prod hD hD'
  have hF := isFraming_stabilise h.1 hf g.m
  have hG := isFraming_stabilise h.1 hg f.m
  have hF' := isFraming_stabilise h.2 hf' g'.m
  have hG' := isFraming_stabilise h.2 hg' f'.m
  have e := relSign_append_prod hD hD' hF hG hF' hG'
    (by rw [(stabilise_level _ _).1, (stabilise_level _ _).1, add_comm])
    (by rw [(stabilise_level _ _).1, (stabilise_level _ _).1, add_comm])
  rw [← relSign_trans hD hF hf hG, ← relSign_trans hD hf hg hG, ← relSign_trans hD' hF' hf' hG',
    ← relSign_trans hD' hf' hg' hG', relSign_comm hD (f := g), relSign_comm hD' (f := g'),
    relSign_stabilise hD h.1 hf, relSign_stabilise hD h.1 hg, relSign_stabilise hD' h.2 hf',
    relSign_stabilise hD' h.2 hg'] at e
  have e1 := relSign_stabilise_prod hD hD' h.1 h.2 hf hf' hi g.m g'.m
  have e2 := relSign_stabilise_prod hD hD' h.1 h.2 hg hg' hi' f.m f'.m
  rw [← relSign_trans hlin (isFraming_prod hf hf') (isFraming_prod hF hF') (isFraming_prod hg hg'),
    ← relSign_trans hlin (isFraming_prod hF hF') (isFraming_prod hG hG') (isFraming_prod hg hg'),
    relSign_comm hlin, e1, e2, one_mul, mul_one]
  refine Eq.trans e ?_
  ring

end Level

/-- A transported sign is computed on every subdivision that is fine enough. -/
theorem exists_finset_chain {D : ℝ → U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 : Set (U → ℝ)} {f g : Border U T} {s : ℤ} (h : TransportSign D (U0 : Set U) T0 Q0 f g s) :
    ∃ F : Finset ℝ, (∀ x ∈ F, x ∈ Icc (0 : ℝ) 1) ∧ ∀ (K : ℕ) (R : Fin (K + 2) → ℝ), R 0 = 0 →
      R (Fin.last (K + 1)) = 1 → StrictMono R → ↑F ⊆ range R → ∃ b : Fin (K + 1) → Border U T,
        (∀ i, IsContinuousFraming D U0 T0 Q0 (Icc (R i.castSucc) (R i.succ)) (b i)) ∧
        relSign (D 0) (U0 : Set U) T0 Q0 f (b 0) * (∏ i : Fin K,
            relSign (D (R i.succ.castSucc)) (U0 : Set U) T0 Q0 (b i.castSucc) (b i.succ)) *
          relSign (D 1) (U0 : Set U) T0 Q0 (b (Fin.last K)) g = s := by
  obtain ⟨hl, N, r, c, h0, h1, hm, hfr, hc, -⟩ := id h
  refine ⟨Finset.univ.image r, ?_, fun K R h0' h1' hm' hr => ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    exact mem_Icc_of_subdivision h0 h1 hm
  have key : ∀ i : Fin (K + 1), ∃ j : Fin (N + 1),
      Icc (R i.castSucc) (R i.succ) ⊆ Icc (r j.castSucc) (r j.succ) := fun i => by
    have hi : R i.castSucc ∈ Ico (0 : ℝ) 1 :=
      ⟨h0' ▸ hm'.monotone (Fin.zero_le _), h1' ▸ hm' (Fin.castSucc_lt_last i)⟩
    obtain ⟨j, hj, hj'⟩ : ∃ j : Fin (N + 1),
        r j.castSucc ≤ R i.castSucc ∧ R i.castSucc < r j.succ := by
      by_contra! hne
      have : ∀ j, r j ≤ R i.castSucc := fun j => by
        induction j using Fin.induction with
        | zero => exact h0 ▸ hi.1
        | succ j hj => exact hne j hj
      exact absurd (h1 ▸ this (Fin.last _)) hi.2.not_ge
    obtain ⟨k, hk⟩ := hr (by simp : r j.succ ∈ _)
    refine ⟨j, Icc_subset_Icc hj ?_⟩
    rw [← hk] at hj' ⊢
    exact hm'.monotone (Fin.castSucc_lt_iff_succ_le.1 (hm'.lt_iff_lt.1 hj'))
  choose j hj using key
  have hb : ∀ i, IsContinuousFraming D U0 T0 Q0 (Icc (R i.castSucc) (R i.succ)) (c (j i)) :=
    fun i => ⟨fun t ht => hfr _ t (hj i ht), fun w hw y =>
      ⟨(hc _ w hw y).1.mono (hj i), fun q hq => ((hc _ w hw y).2 q hq).mono (hj i)⟩⟩
  exact ⟨fun i => c (j i), hb, TransportSign.eq_sign (f0 := f) (f1 := g)
    ⟨hl, K, R, _, h0', h1', hm', fun i => (hb i).1, fun i => (hb i).2, rfl⟩ h⟩

/-- The solutions of the equations of a product depend continuously on a parameter if those of both
factors do. -/
theorem isContinuousFraming_prod {X : Type*} [TopologicalSpace X] {D : X → U → T}
    {D' : X → U' → T'} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {Q0' : Set (U' → ℝ)} {S : Set X}
    {f : Border U T} {f' : Border U' T'} (hf : IsContinuousFraming D U0 T0 Q0 S f)
    (hf' : IsContinuousFraming D' U0' T0' Q0' S f') :
    IsContinuousFraming (fun x (p : U × U') => (D x p.1, D' x p.2)) (U0.prod U0' : Set (U × U'))
      (T0.prod T0') (prodForms Q0 Q0') S ((inlBorder f).append (inrBorder f')) := by
  refine ⟨fun x hx => isFraming_prod (hf.1 x hx) (hf'.1 x hx), fun w hw y => ?_⟩
  obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = Fin.append (m := f.n) (n := f'.n) y₁ y₂ :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := y)).symm⟩
  have e := fun x hx => solve_append_prod (hf.1 x hx) (hf'.1 x hx) hw.1 hw.2 y₁ y₂
  obtain ⟨h1, h2⟩ := hf.2 w.1 hw.1 y₁
  obtain ⟨h1', h2'⟩ := hf'.2 w.2 hw.2 y₂
  refine ⟨ContinuousOn.congr ?_ fun x hx => congrArg Prod.snd (e x hx), ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact continuousOn_pi.1 h1 j
    · simp only [Fin.append_right]
      exact continuousOn_pi.1 h1' j
  · rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (h2 q hq).congr fun x hx => congrArg (fun z => q z.1.1) (e x hx)
    · exact (h2' q hq).congr fun x hx => congrArg (fun z => q z.1.2) (e x hx)

/-- **Signs of transport multiply.**  Along a path of products of operators, the second ones of
index zero, two products of framings differ by the product of the signs. -/
theorem transportSign_prod {D : ℝ → U → T} {D' : ℝ → U' → T'} {U0 : Set U} {T0 : Set T}
    {Q0 : Set (U → ℝ)} {U0' : Set U'} {T0' : Set T'} {Q0' : Set (U' → ℝ)} {f g : Border U T}
    {f' g' : Border U' T'} {s s' : ℤ} (h : TransportSign D U0 T0 Q0 f g s)
    (h' : TransportSign D' U0' T0' Q0' f' g' s') (hs : s ≠ 0) (hs' : s' ≠ 0) (hi : f'.m = f'.n) :
    TransportSign (fun t (p : U × U') => (D t p.1, D' t p.2)) (U0 ×ˢ U0') (T0 ×ˢ T0')
      (prodForms Q0 Q0') ((inlBorder f).append (inrBorder f'))
      ((inlBorder g).append (inrBorder g')) (s * s') := by
  obtain ⟨⟨U0, rfl, -⟩, T0, rfl⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨U0', rfl, -⟩, T0', rfl⟩ := h'.1 0 ⟨le_rfl, zero_le_one⟩
  have hD := fun t ht => (h.1 t ht).isLinearMap
  have hD' := fun t ht => (h'.1 t ht).isLinearMap
  have hf : f.IsFraming (D 0) U0 T0 Q0 := by_contra fun hc => hs (h.eq_zero_left hc)
  have hg : g.IsFraming (D 1) U0 T0 Q0 := by_contra fun hc => hs (h.eq_zero_right hc)
  have hf' : f'.IsFraming (D' 0) U0' T0' Q0' := by_contra fun hc => hs' (h'.eq_zero_left hc)
  have hg' : g'.IsFraming (D' 1) U0' T0' Q0' := by_contra fun hc => hs' (h'.eq_zero_right hc)
  obtain ⟨F, hF, chain⟩ := exists_finset_chain h
  obtain ⟨F', hF', chain'⟩ := exists_finset_chain h'
  -- a common subdivision
  obtain ⟨K, R, h0, h1, hm, hR⟩ : ∃ (K : ℕ) (R : Fin (K + 2) → ℝ), R 0 = 0 ∧
      R (Fin.last (K + 1)) = 1 ∧ StrictMono R ∧ (↑(F ∪ F') : Set ℝ) ⊆ range R := by
    set P : Finset ℝ := {0, 1} ∪ (F ∪ F') with hP
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le' ((Finset.card_pair (zero_ne_one' ℝ)).ge.trans
      (Finset.card_le_card (Finset.subset_union_left (s₂ := F ∪ F'))))
    set R := P.orderEmbOfFin hK
    have hr : range R = P := Finset.range_orderEmbOfFin P hK
    have hI : ∀ j, R j ∈ Icc (0 : ℝ) 1 := fun j => by
      have hj := Finset.orderEmbOfFin_mem P hK j
      simp only [hP, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with (hj | hj) | hj | hj
      · exact ⟨hj.ge, hj.le.trans zero_le_one⟩
      · exact ⟨zero_le_one.trans hj.ge, hj.le⟩
      · exact hF _ hj
      · exact hF' _ hj
    obtain ⟨j, hj⟩ : (0 : ℝ) ∈ range R := by simp [hr, hP]
    obtain ⟨k, hk⟩ : (1 : ℝ) ∈ range R := by simp [hr, hP]
    refine ⟨K, R, le_antisymm ?_ (hI _).1, le_antisymm (hI _).2 ?_, R.strictMono, ?_⟩
    · exact (R.monotone (Fin.zero_le j)).trans hj.le
    · exact hk.ge.trans (R.monotone (Fin.le_last k))
    · rw [hr]
      exact_mod_cast Finset.subset_union_right
  obtain ⟨b, hb, rfl⟩ := chain K R h0 h1 hm ((by simp : (F : Set ℝ) ⊆ ↑(F ∪ F')).trans hR)
  obtain ⟨b', hb', rfl⟩ := chain' K R h0 h1 hm ((by simp : (F' : Set ℝ) ⊆ ↑(F ∪ F')).trans hR)
  have hr := mem_Icc_of_subdivision h0 h1 hm
  have hle : ∀ i : Fin (K + 1), R i.castSucc ≤ R i.succ := fun i => (hm i.castSucc_lt_succ).le
  have hc := fun i => isContinuousFraming_prod (hb i) (hb' i)
  have l0 : (0 : ℝ) ∈ Icc (R (Fin.castSucc 0)) (R (Fin.succ (0 : Fin (K + 1)))) :=
    ⟨h0.le, (hr _).1⟩
  have l1 : (1 : ℝ) ∈ Icc (R (Fin.last K).castSucc) (R (Fin.last K).succ) := ⟨(hr _).2, h1.ge⟩
  have ml : ∀ i : Fin K, R i.succ.castSucc ∈ Icc (R i.castSucc.castSucc) (R i.castSucc.succ) :=
    fun i => ⟨hle i.castSucc, le_rfl⟩
  have mr : ∀ i : Fin K, R i.succ.castSucc ∈ Icc (R i.succ.castSucc) (R i.succ.succ) :=
    fun i => ⟨le_rfl, hle i.succ⟩
  have hi' : ∀ i, (b' i).m = (b' i).n := fun i => by
    induction i using Fin.induction with
    | zero =>
      have := hf'.index_eq (hD' 0 ⟨le_rfl, zero_le_one⟩) ((hb' 0).1 0 l0)
      omega
    | succ i hi =>
      have := ((hb' i.castSucc).1 _ (ml i)).index_eq (hD' _ (hr _)) ((hb' i.succ).1 _ (mr i))
      omega
  refine ⟨fun t ht => IsLinearOn.of_isLinearMap (U0 := U0.prod U0') (T0 := T0.prod T0')
    (isLinearMap_prod (hD t ht) (hD' t ht)), K, R, _, h0, h1, hm, fun i => (hc i).1,
    fun i => (hc i).2, ?_⟩
  have e0 := relSign_prod (hD 0 ⟨le_rfl, zero_le_one⟩) (hD' 0 ⟨le_rfl, zero_le_one⟩) hf
    ((hb 0).1 0 l0) hf' ((hb' 0).1 0 l0) hi
  have e1 := relSign_prod (hD 1 ⟨zero_le_one, le_rfl⟩) (hD' 1 ⟨zero_le_one, le_rfl⟩)
    ((hb _).1 1 l1) hg ((hb' _).1 1 l1) hg' (hi' _)
  have ek := fun i : Fin K => relSign_prod (hD _ (hr i.succ.castSucc)) (hD' _ (hr i.succ.castSucc))
    ((hb i.castSucc).1 _ (ml i)) ((hb i.succ).1 _ (mr i)) ((hb' i.castSucc).1 _ (ml i))
    ((hb' i.succ).1 _ (mr i)) (hi' _)
  refine (congrArg₂ _ (congrArg₂ _ e0 (Finset.prod_congr rfl fun i _ => ek i)) e1).trans ?_
  rw [Finset.prod_mul_distrib]
  ring

end FloerAnalysis.Orientation
