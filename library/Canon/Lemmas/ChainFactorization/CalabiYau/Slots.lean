/-
Extended Calabi–Yau categories evaluated on named intervals.
-/
import Canon.ChainFactorization.CalabiYau.Extended
import Mathlib.Data.List.NodupEquivFin

/-!
# Named intervals

A list of intervals is conveniently handled as a list of tags without repetition together with the
interval at each tag, so that a permutation is determined by its source and target.  For an
extended Calabi–Yau category this gives maps `relabel` between the values at two orders of the
same tags, and the discs acting on tags.
-/

universe w u v t

open scoped TensorProduct

namespace ChainFactorization

variable {Λ : Type u} {ι : Type t} (lab : ι → Λ × Λ)

namespace IntervalPerm

/-- A permutation of labelled intervals that carries each tag of `S` to the same tag of `T`. -/
def KeepsTags {S T : List ι} (σ : IntervalPerm (S.map lab) (T.map lab)) : Prop :=
  ∀ (i : Fin (S.map lab).length),
    T.get ((σ.equiv i).cast (List.length_map lab)) = S.get (i.cast (List.length_map lab))

variable {lab} {S T U : List ι}

/-- At distinct tags only one permutation keeps the tags. -/
theorem KeepsTags.eq (hT : T.Nodup) {σ τ : IntervalPerm (S.map lab) (T.map lab)}
    (hσ : σ.KeepsTags lab) (hτ : τ.KeepsTags lab) : σ = τ :=
  IntervalPerm.ext <| Equiv.ext fun i => Fin.cast_injective _ <|
    hT.injective_get <| (hσ i).trans (hτ i).symm

/-- Composites keep the tags. -/
theorem KeepsTags.trans {σ : IntervalPerm (S.map lab) (T.map lab)}
    {τ : IntervalPerm (T.map lab) (U.map lab)} (hσ : σ.KeepsTags lab) (hτ : τ.KeepsTags lab) :
    (σ.trans τ).KeepsTags lab :=
  fun i => (hτ (σ.equiv i)).trans (hσ i)

/-- The identity keeps the tags. -/
theorem keepsTags_refl : (IntervalPerm.refl (S.map lab)).KeepsTags lab := fun _ => rfl

variable (lab) in
/-- The permutation between two orders of the same tags. -/
noncomputable def ofPerm [DecidableEq ι] (h : S.Perm T) (hS : S.Nodup) :
    IntervalPerm (S.map lab) (T.map lab) where
  equiv := (finCongr (List.length_map lab)).trans <| (hS.getEquiv S).trans <|
    (Equiv.subtypeEquivRight fun _ => h.mem_iff).trans <|
      ((h.nodup_iff.1 hS).getEquiv T).symm.trans (finCongr (List.length_map lab).symm)
  get_equiv i := by
    simp [List.get_eq_getElem]

/-- The permutation between two orders keeps the tags. -/
theorem keepsTags_ofPerm [DecidableEq ι] (h : S.Perm T) (hS : S.Nodup) :
    (ofPerm lab h hS).KeepsTags lab := fun i => by
  simp [ofPerm, List.get_eq_getElem]

/-- Equalities of lists of tags keep the tags. -/
theorem keepsTags_ofEq (e : S = T) :
    (IntervalPerm.ofEq (congrArg (List.map lab) e)).KeepsTags lab := fun i => by
  subst e
  rfl

/-- Tags seen through the splitting of the positions of a concatenation. -/
theorem get_map_append (S T : List ι) (i : Fin (S.map lab ++ T.map lab).length) :
    (S ++ T).get (i.cast (by simp)) =
      (appendEquiv (S.map lab) (T.map lab) i).elim
        (fun a => S.get (a.cast (List.length_map lab)))
        (fun b => T.get (b.cast (List.length_map lab))) := by
  obtain ⟨x, rfl⟩ := (appendEquiv (S.map lab) (T.map lab)).symm.surjective i
  rw [Equiv.apply_symm_apply]
  rcases x with a | b
  · simp [appendEquiv, finSumFinEquiv, List.getElem_append_left (by simpa using a.isLt)]
  · simp [appendEquiv, finSumFinEquiv, List.getElem_append_right]

/-- Side by side, read on tags. -/
theorem KeepsTags.append {S' T' : List ι} {σ : IntervalPerm (S.map lab) (S'.map lab)}
    {τ : IntervalPerm (T.map lab) (T'.map lab)} (hσ : σ.KeepsTags lab) (hτ : τ.KeepsTags lab) :
    (((IntervalPerm.ofEq List.map_append).trans (σ.append τ)).trans
      (IntervalPerm.ofEq List.map_append.symm) :
        IntervalPerm ((S ++ T).map lab) ((S' ++ T').map lab)).KeepsTags lab := fun i => by
  have h := get_map_append (lab := lab) S T (i.cast (by simp))
  have h' := get_map_append (lab := lab) S' T' ((σ.append τ).equiv (i.cast (by simp)))
  simp only [IntervalPerm.trans, IntervalPerm.ofEq, Equiv.trans_apply, finCongr_apply,
    Fin.cast_cast] at h h' ⊢
  rw [h', h]
  obtain ⟨x, hx⟩ : ∃ x, appendEquiv (S.map lab) (T.map lab) (i.cast (by simp)) = x := ⟨_, rfl⟩
  simp only [IntervalPerm.append, Equiv.trans_apply, Equiv.apply_symm_apply, hx]
  cases x with
  | inl a => exact hσ a
  | inr b => exact hτ b

/-- Exchange, read on tags. -/
theorem keepsTags_swap (S T : List ι) :
    (((IntervalPerm.ofEq List.map_append).trans (IntervalPerm.swap (S.map lab) (T.map lab))).trans
      (IntervalPerm.ofEq List.map_append.symm) :
        IntervalPerm ((S ++ T).map lab) ((T ++ S).map lab)).KeepsTags lab := fun i => by
  have h := get_map_append (lab := lab) S T (i.cast (by simp))
  have h' := get_map_append (lab := lab) T S
    ((IntervalPerm.swap (S.map lab) (T.map lab)).equiv (i.cast (by simp)))
  simp only [IntervalPerm.trans, IntervalPerm.ofEq, Equiv.trans_apply, finCongr_apply,
    Fin.cast_cast] at h h' ⊢
  rw [h', h]
  simp only [IntervalPerm.swap, Equiv.trans_apply, Equiv.apply_symm_apply]
  cases appendEquiv (S.map lab) (T.map lab) (i.cast (by simp)) <;> rfl

/-- Exchange of the last two of three sequences, read on tags. -/
theorem keepsTags_swapLast (S T U : List ι) :
    (((IntervalPerm.ofEq (by simp [List.map_append])).trans
        (IntervalPerm.swapLast (S.map lab) (T.map lab) (U.map lab))).trans
      (IntervalPerm.ofEq (by simp [List.map_append])) :
        IntervalPerm (((S ++ T) ++ U).map lab) (((S ++ U) ++ T).map lab)).KeepsTags lab := by
  have h := ((keepsTags_refl (lab := lab) (S := S)).append (keepsTags_swap (lab := lab) T U))
  have h' := ((keepsTags_ofEq (lab := lab) (List.append_assoc S T U)).trans h).trans
    (keepsTags_ofEq (lab := lab) (List.append_assoc S U T).symm)
  have key : ∀ {α β β' γ γ' : List (Λ × Λ)} (e : β = β') (e' : γ' = γ) (σ : IntervalPerm β' γ'),
      (IntervalPerm.refl α).append (((IntervalPerm.ofEq e).trans σ).trans (IntervalPerm.ofEq e')) =
        ((IntervalPerm.ofEq (congrArg (α ++ ·) e)).trans ((IntervalPerm.refl α).append σ)).trans
          (IntervalPerm.ofEq (congrArg (α ++ ·) e')) := by
    rintro α β _ γ _ rfl rfl σ
    have : ∀ {δ ε : List (Λ × Λ)} (τ : IntervalPerm δ ε),
        ((IntervalPerm.ofEq rfl).trans τ).trans (IntervalPerm.ofEq rfl) = τ :=
      fun τ => IntervalPerm.ext (Equiv.ext fun _ => rfl)
    rw [this, this]
  rw [key] at h'
  convert h' using 1
  exact IntervalPerm.ext (Equiv.ext fun i => by
    simp [IntervalPerm.trans, IntervalPerm.swapLast, IntervalPerm.ofEq])

end IntervalPerm

namespace IntervalFunctor

variable {K : Type w} [CommRing K] (Φ : IntervalFunctor.{w, u, v} K Λ)

open Classical in
/-- The map between the values at two orders of the same tags; `0` between other lists. -/
noncomputable def relabel (S T : List ι) : Φ.obj (S.map lab) →ₗ[K] Φ.obj (T.map lab) :=
  if h : S.Perm T ∧ S.Nodup then Φ.perm (IntervalPerm.ofPerm lab h.1 h.2) else 0

/-- The comparison map on tags. -/
def slotComparison (S T : List ι) :
    Φ.obj (S.map lab) ⊗[K] Φ.obj (T.map lab) →ₗ[K] Φ.obj ((S ++ T).map lab) :=
  Φ.perm (IntervalPerm.ofEq List.map_append.symm) ∘ₗ Φ.comparison (S.map lab) (T.map lab)

variable {lab} {S T U : List ι}

/-- Permutations along equalities compose. -/
theorem perm_ofEq_trans {α β γ : List (Λ × Λ)} (h : α = β) (h' : β = γ) (x : Φ.obj α) :
    Φ.perm (IntervalPerm.ofEq h') (Φ.perm (IntervalPerm.ofEq h) x) =
      Φ.perm (IntervalPerm.ofEq (h.trans h')) x := by
  rw [← Φ.perm_trans]
  congr 2

/-- A permutation along a trivial equality is the identity. -/
theorem perm_ofEq_self {α : List (Λ × Λ)} (h : α = α) (x : Φ.obj α) :
    Φ.perm (IntervalPerm.ofEq h) x = x := by
  rw [show IntervalPerm.ofEq h = IntervalPerm.refl α from
    IntervalPerm.ext (Equiv.ext fun _ => rfl), Φ.perm_refl]

/-- Between other lists `relabel` is zero. -/
theorem relabel_of_not (h : ¬(S.Perm T ∧ S.Nodup)) : Φ.relabel lab S T = 0 :=
  dif_neg h

/-- A permutation that keeps the tags is `relabel`. -/
theorem relabel_eq_perm (h : S.Perm T) (hS : S.Nodup) {σ : IntervalPerm (S.map lab) (T.map lab)}
    (hσ : σ.KeepsTags lab) : Φ.relabel lab S T = Φ.perm σ := by
  classical
  rw [relabel, dif_pos ⟨h, hS⟩]
  congr 1
  exact IntervalPerm.KeepsTags.eq (h.nodup_iff.1 hS) (IntervalPerm.keepsTags_ofPerm h hS) hσ

/-- Between equal lists `relabel` is the permutation along the equality. -/
theorem relabel_eq_ofEq (e : S = T) (hS : S.Nodup) :
    Φ.relabel lab S T = Φ.perm (IntervalPerm.ofEq (congrArg (List.map lab) e)) :=
  Φ.relabel_eq_perm (e ▸ List.Perm.refl S) hS (IntervalPerm.keepsTags_ofEq e)

/-- Keeping the order changes nothing. -/
theorem relabel_refl (hS : S.Nodup) (x : Φ.obj (S.map lab)) : Φ.relabel lab S S x = x := by
  rw [Φ.relabel_eq_perm (List.Perm.refl S) hS IntervalPerm.keepsTags_refl, Φ.perm_refl]

/-- Two reorderings compose. -/
theorem relabel_trans (h : S.Perm T) (x : Φ.obj (S.map lab)) :
    Φ.relabel lab T U (Φ.relabel lab S T x) = Φ.relabel lab S U x := by
  classical
  by_cases hS : S.Nodup
  · by_cases h' : T.Perm U
    · have hT := h.nodup_iff.1 hS
      rw [Φ.relabel_eq_perm h' hT (IntervalPerm.keepsTags_ofPerm h' hT),
        Φ.relabel_eq_perm h hS (IntervalPerm.keepsTags_ofPerm h hS),
        Φ.relabel_eq_perm (h.trans h') hS
          ((IntervalPerm.keepsTags_ofPerm h hS).trans (IntervalPerm.keepsTags_ofPerm h' hT)),
        Φ.perm_trans]
    · rw [Φ.relabel_of_not fun H => h' H.1, Φ.relabel_of_not fun H => h' (h.symm.trans H.1)]
      rfl
  · rw [Φ.relabel_of_not (S := S) (T := T) fun H => hS H.2,
      Φ.relabel_of_not (S := S) (T := U) fun H => hS H.2]
    simp

/-- Reordering keeps degrees. -/
theorem relabel_mem {p : ℤ} {x : Φ.obj (S.map lab)} (hx : x ∈ Φ.deg (S.map lab) p) :
    Φ.relabel lab S T x ∈ Φ.deg (T.map lab) p := by
  classical
  rw [relabel]
  split
  · exact Φ.perm_mem _ hx
  · exact zero_mem _

/-- Reordering commutes with the differentials. -/
theorem d_relabel (x : Φ.obj (S.map lab)) :
    Φ.d _ (Φ.relabel lab S T x) = Φ.relabel lab S T (Φ.d _ x) := by
  classical
  rw [relabel]
  split
  · exact Φ.d_perm _ x
  · simp

/-- The comparison maps commute with reordering on each side. -/
theorem slotComparison_relabel {S' T' : List ι} (h : S.Perm S') (h' : T.Perm T')
    (hST : (S ++ T).Nodup) (x : Φ.obj (S.map lab)) (y : Φ.obj (T.map lab)) :
    Φ.slotComparison lab S' T' (Φ.relabel lab S S' x ⊗ₜ Φ.relabel lab T T' y) =
      Φ.relabel lab (S ++ T) (S' ++ T') (Φ.slotComparison lab S T (x ⊗ₜ y)) := by
  classical
  have hσ := IntervalPerm.keepsTags_ofPerm (lab := lab) h hST.of_append_left
  have hτ := IntervalPerm.keepsTags_ofPerm (lab := lab) h' hST.of_append_right
  rw [Φ.relabel_eq_perm h hST.of_append_left hσ, Φ.relabel_eq_perm h' hST.of_append_right hτ,
    Φ.relabel_eq_perm (h.append h') hST (hσ.append hτ)]
  simp only [slotComparison, LinearMap.comp_apply, Φ.comparison_perm, Φ.perm_trans,
    Φ.perm_ofEq_trans, Φ.perm_ofEq_self]

/-- Exchanging the two sides of a comparison costs the Koszul sign. -/
theorem relabel_slotComparison_swap (hST : (S ++ T).Nodup) {p q : ℤ} {x : Φ.obj (S.map lab)}
    {y : Φ.obj (T.map lab)} (hx : x ∈ Φ.deg _ p) (hy : y ∈ Φ.deg _ q) :
    Φ.relabel lab (S ++ T) (T ++ S) (Φ.slotComparison lab S T (x ⊗ₜ y)) =
      (p * q).negOnePow • Φ.slotComparison lab T S (y ⊗ₜ x) := by
  rw [Φ.relabel_eq_perm List.perm_append_comm hST (IntervalPerm.keepsTags_swap S T)]
  simp only [slotComparison, LinearMap.comp_apply, Φ.perm_trans, Φ.perm_ofEq_trans,
    Φ.perm_ofEq_self, Φ.comparison_symm hx hy, LinearMap.map_smul_of_tower]

end IntervalFunctor

namespace UnitalExtendedCalabiYau

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim)

/-- A disc acting on the tags `I`, leaving the tags `O`, beside the tags `S`. -/
def slotAct (g : Disc Λ) {I O : List ι} (hI : I.map lab = g.source) (hO : O.map lab = g.target)
    (S : List ι) : Φ.obj ((S ++ I).map lab) →ₗ[K] Φ.obj ((S ++ O).map lab) :=
  Φ.perm (IntervalPerm.ofEq (show S.map lab ++ g.target = (S ++ O).map lab by simp [hO])) ∘ₗ
    Φ.act g (S.map lab) ∘ₗ
      Φ.perm (IntervalPerm.ofEq (show (S ++ I).map lab = S.map lab ++ g.source by simp [hI]))

variable {lab} {S T U : List ι} {g : Disc Λ} {I O : List ι} {hI : I.map lab = g.source}
  {hO : O.map lab = g.target}

/-- A disc on named intervals has its degree. -/
theorem slotAct_mem {p : ℤ} {x : Φ.obj ((S ++ I).map lab)} (hx : x ∈ Φ.deg _ p) :
    Φ.slotAct lab g hI hO S x ∈ Φ.deg _ (p + g.deg dim) := by
  simp only [slotAct, LinearMap.comp_apply]
  exact Φ.perm_mem _ (Φ.act_mem g _ (Φ.perm_mem _ hx))

/-- The differential of a disc on named intervals. -/
theorem d_slotAct (x : Φ.obj ((S ++ I).map lab)) :
    Φ.d _ (Φ.slotAct lab g hI hO S x) =
      (g.deg dim).negOnePow • Φ.slotAct lab g hI hO S (Φ.d _ x) +
        Φ.perm (IntervalPerm.ofEq (show S.map lab ++ g.target = (S ++ O).map lab by simp [hO]))
          (Φ.toIntervalFunctor.discBoundary Φ.act g (S.map lab)
            (Φ.perm (IntervalPerm.ofEq
              (show (S ++ I).map lab = S.map lab ++ g.source by simp [hI])) x)) := by
  simp only [slotAct, LinearMap.comp_apply, Φ.d_perm, Φ.d_act, map_add,
    LinearMap.map_smul_of_tower]

/-- A disc commutes with reordering the tags beside it. -/
theorem slotAct_relabel (h : S.Perm T) (hSI : (S ++ I).Nodup) (hSO : (S ++ O).Nodup)
    (x : Φ.obj ((S ++ I).map lab)) :
    Φ.slotAct lab g hI hO T (Φ.relabel lab (S ++ I) (T ++ I) x) =
      Φ.relabel lab (S ++ O) (T ++ O) (Φ.slotAct lab g hI hO S x) := by
  classical
  have hσ := IntervalPerm.keepsTags_ofPerm (lab := lab) h hSI.of_append_left
  rw [Φ.relabel_eq_perm (h.append_right I) hSI (hσ.append IntervalPerm.keepsTags_refl),
    Φ.relabel_eq_perm (h.append_right O) hSO (hσ.append IntervalPerm.keepsTags_refl)]
  generalize IntervalPerm.ofPerm lab h hSI.of_append_left = σ
  have e₁ : ∀ (J : List (Λ × Λ)) (hJ : I.map lab = J) (y : Φ.obj (S.map lab ++ I.map lab)),
      Φ.perm (IntervalPerm.ofEq (show T.map lab ++ I.map lab = T.map lab ++ J by rw [hJ]))
          (Φ.perm (σ.append (IntervalPerm.refl (I.map lab))) y) =
        Φ.perm (σ.append (IntervalPerm.refl J))
          (Φ.perm (IntervalPerm.ofEq (show S.map lab ++ I.map lab = S.map lab ++ J by rw [hJ])) y)
      := by
    rintro _ rfl y
    rw [Φ.perm_ofEq_self, Φ.perm_ofEq_self]
  have e₂ : ∀ (J : List (Λ × Λ)) (hJ : J = O.map lab) (y : Φ.obj (S.map lab ++ J)),
      Φ.perm (σ.append (IntervalPerm.refl (O.map lab)))
          (Φ.perm (IntervalPerm.ofEq (show S.map lab ++ J = S.map lab ++ O.map lab by rw [hJ])) y) =
        Φ.perm (IntervalPerm.ofEq (show T.map lab ++ J = T.map lab ++ O.map lab by rw [hJ]))
          (Φ.perm (σ.append (IntervalPerm.refl J)) y) := by
    rintro _ rfl y
    rw [Φ.perm_ofEq_self, Φ.perm_ofEq_self]
  simp only [slotAct, LinearMap.comp_apply, Φ.perm_trans, Φ.perm_ofEq_trans]
  rw [← Φ.perm_ofEq_trans (β := T.map lab ++ I.map lab) _
    (show T.map lab ++ I.map lab = T.map lab ++ g.source by rw [hI])]
  simp only [Φ.perm_ofEq_self]
  rw [e₁ g.source hI, Φ.perm_ofEq_trans, ← Φ.act_perm]
  rw [← Φ.perm_ofEq_trans (β := S.map lab ++ O.map lab)
    (show S.map lab ++ g.target = S.map lab ++ O.map lab by rw [hO]) _]
  simp only [Φ.perm_ofEq_self]
  rw [e₂ g.target hO.symm, Φ.perm_ofEq_trans]
  all_goals rfl

/-- A disc passes the comparison map with the Koszul sign. -/
theorem slotComparison_slotAct {P : List ι} (hPI : (P ++ (S ++ I)).Nodup)
    (hPO : (P ++ (S ++ O)).Nodup) {p : ℤ} {x : Φ.obj (P.map lab)} (hx : x ∈ Φ.deg _ p)
    (y : Φ.obj ((S ++ I).map lab)) :
    Φ.slotComparison lab P (S ++ O) (x ⊗ₜ Φ.slotAct lab g hI hO S y) =
      (p * g.deg dim).negOnePow • Φ.relabel lab ((P ++ S) ++ O) (P ++ (S ++ O))
        (Φ.slotAct lab g hI hO (P ++ S) (Φ.relabel lab (P ++ (S ++ I)) ((P ++ S) ++ I)
          (Φ.slotComparison lab P (S ++ I) (x ⊗ₜ y)))) := by
  have eS : ∀ {α β : List (Λ × Λ)} (e : α = β) (y : Φ.obj α),
      Φ.comparison (P.map lab) β (x ⊗ₜ Φ.perm (IntervalPerm.ofEq e) y) =
        Φ.perm (IntervalPerm.ofEq (congrArg (P.map lab ++ ·) e))
          (Φ.comparison (P.map lab) α (x ⊗ₜ y)) := by
    rintro α _ rfl y
    rw [Φ.perm_ofEq_self, Φ.perm_ofEq_self]
  have eα : ∀ {α β : List (Λ × Λ)} (e : α = β) (z : Φ.obj (α ++ g.source)),
      Φ.act g β (Φ.perm (IntervalPerm.ofEq (congrArg (· ++ g.source) e)) z) =
        Φ.perm (IntervalPerm.ofEq (congrArg (· ++ g.target) e)) (Φ.act g α z) := by
    rintro α _ rfl z
    rw [Φ.perm_ofEq_self, Φ.perm_ofEq_self]
  rw [Φ.relabel_eq_ofEq (List.append_assoc P S O) (by rwa [List.append_assoc]),
    Φ.relabel_eq_ofEq (List.append_assoc P S I).symm hPI]
  simp only [slotAct, IntervalFunctor.slotComparison, LinearMap.comp_apply, eS]
  rw [Φ.act_comparison g _ _ _ hx, eS]
  simp only [LinearMap.map_smul_of_tower, Φ.perm_ofEq_trans]
  congr 1
  rw [← Φ.perm_ofEq_trans (β := (P.map lab ++ S.map lab) ++ g.source)
    (show P.map lab ++ (S ++ I).map lab = (P.map lab ++ S.map lab) ++ g.source by simp [hI])
    (show (P.map lab ++ S.map lab) ++ g.source = (P ++ S).map lab ++ g.source by
      rw [List.map_append]), eα List.map_append.symm, Φ.perm_ofEq_trans]

/-- The exchange of the last two of three groups of tags, in intervals. -/
theorem relabel_swapLast (hN : ((S ++ T) ++ U).Nodup) (x : Φ.obj (((S ++ T) ++ U).map lab)) :
    Φ.relabel lab ((S ++ T) ++ U) ((S ++ U) ++ T) x =
      Φ.perm (IntervalPerm.ofEq (show (S.map lab ++ U.map lab) ++ T.map lab =
          ((S ++ U) ++ T).map lab by simp [List.map_append]))
        (Φ.perm (IntervalPerm.swapLast (S.map lab) (T.map lab) (U.map lab))
          (Φ.perm (IntervalPerm.ofEq (show ((S ++ T) ++ U).map lab =
            (S.map lab ++ T.map lab) ++ U.map lab by simp [List.map_append])) x)) := by
  rw [Φ.relabel_eq_perm (by rw [List.append_assoc, List.append_assoc]
                            exact List.perm_append_comm.append_left S) hN
    (IntervalPerm.keepsTags_swapLast S T U), Φ.perm_trans, Φ.perm_trans]

/-- A disc at `α`, read at equal intervals `β`. -/
theorem act_ofEq {α β : List (Λ × Λ)} (e : α = β) (g : Disc Λ) (z : Φ.obj (α ++ g.source)) :
    Φ.act g β (Φ.perm (IntervalPerm.ofEq (congrArg (· ++ g.source) e)) z) =
      Φ.perm (IntervalPerm.ofEq (congrArg (· ++ g.target) e)) (Φ.act g α z) := by
  subst e
  rw [Φ.perm_ofEq_self, Φ.perm_ofEq_self]

variable {h : Disc Λ} {J M : List ι} {hJ : J.map lab = h.source} {hM : M.map lab = h.target}

/-- Two discs on disjoint tags commute up to the Koszul sign. -/
theorem slotAct_slotAct (hIJ : ((S ++ I) ++ J).Nodup) (hOJ : ((S ++ J) ++ O).Nodup)
    (hIM : ((S ++ I) ++ M).Nodup) (hOM : ((S ++ M) ++ O).Nodup)
    (x : Φ.obj (((S ++ I) ++ J).map lab)) :
    Φ.slotAct lab h hJ hM (S ++ O) (Φ.relabel lab ((S ++ J) ++ O) ((S ++ O) ++ J)
        (Φ.slotAct lab g hI hO (S ++ J) (Φ.relabel lab ((S ++ I) ++ J) ((S ++ J) ++ I) x))) =
      (g.deg dim * h.deg dim).negOnePow • Φ.relabel lab ((S ++ M) ++ O) ((S ++ O) ++ M)
        (Φ.slotAct lab g hI hO (S ++ M) (Φ.relabel lab ((S ++ I) ++ M) ((S ++ M) ++ I)
          (Φ.slotAct lab h hJ hM (S ++ I) x))) := by
  have key := Φ.act_act g h (S.map lab) (Φ.perm (IntervalPerm.ofEq (show ((S ++ I) ++ J).map lab =
    (S.map lab ++ g.source) ++ h.source by simp [List.map_append, hI, hJ])) x)
  simp only [IntervalFunctor.actBetween, LinearMap.comp_apply] at key
  rw [Φ.relabel_swapLast hIJ, Φ.relabel_swapLast hOJ, Φ.relabel_swapLast hIM,
    Φ.relabel_swapLast hOM]
  simp only [slotAct, LinearMap.comp_apply, Φ.perm_ofEq_trans]
  have gen : ∀ (i o j m a b c a' : List (Λ × Λ)) (_ : i = g.source) (_ : o = g.target)
      (_ : j = h.source) (_ : m = h.target) (_ : a = S.map lab ++ i) (_ : b = S.map lab ++ j)
      (_ : c = S.map lab ++ o) (_ : a' = S.map lab ++ m) (X Y : List (Λ × Λ))
      (_ : X = (S.map lab ++ g.source) ++ h.source) (w : Φ.obj X)
      (p₁ : X = (S.map lab ++ i) ++ j) (p₂ : (S.map lab ++ j) ++ i = b ++ g.source)
      (p₃ : b ++ g.target = (S.map lab ++ j) ++ o) (p₄ : (S.map lab ++ o) ++ j = c ++ h.source)
      (p₅ : c ++ h.target = Y) (q₁ : X = a ++ h.source) (q₂ : a ++ h.target = (S.map lab ++ i) ++ m)
      (q₃ : (S.map lab ++ m) ++ i = a' ++ g.source) (q₄ : a' ++ g.target = (S.map lab ++ m) ++ o)
      (q₅ : (S.map lab ++ o) ++ m = Y),
      Φ.act h (S.map lab ++ g.target) (Φ.perm (IntervalPerm.swapLast (S.map lab) h.source g.target)
          (Φ.act g (S.map lab ++ h.source)
            (Φ.perm (IntervalPerm.swapLast (S.map lab) g.source h.source)
              (Φ.perm (IntervalPerm.ofEq (by assumption)) w)))) =
        (g.deg dim * h.deg dim).negOnePow •
          Φ.perm (IntervalPerm.swapLast (S.map lab) h.target g.target)
            (Φ.act g (S.map lab ++ h.target)
              (Φ.perm (IntervalPerm.swapLast (S.map lab) g.source h.target)
                (Φ.act h (S.map lab ++ g.source) (Φ.perm (IntervalPerm.ofEq (by assumption)) w)))) →
      Φ.perm (IntervalPerm.ofEq p₅) (Φ.act h c (Φ.perm (IntervalPerm.ofEq p₄)
          (Φ.perm (IntervalPerm.swapLast (S.map lab) j o) (Φ.perm (IntervalPerm.ofEq p₃)
            (Φ.act g b (Φ.perm (IntervalPerm.ofEq p₂)
              (Φ.perm (IntervalPerm.swapLast (S.map lab) i j)
                (Φ.perm (IntervalPerm.ofEq p₁) w)))))))) =
        (g.deg dim * h.deg dim).negOnePow • Φ.perm (IntervalPerm.ofEq q₅)
          (Φ.perm (IntervalPerm.swapLast (S.map lab) m o) (Φ.perm (IntervalPerm.ofEq q₄)
            (Φ.act g a' (Φ.perm (IntervalPerm.ofEq q₃)
              (Φ.perm (IntervalPerm.swapLast (S.map lab) i m) (Φ.perm (IntervalPerm.ofEq q₂)
                (Φ.act h a (Φ.perm (IntervalPerm.ofEq q₁) w)))))))) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl _ Y rfl w _ _ _ _ p₅ _ _ _ _ _ H
    subst p₅
    simp only [Φ.perm_ofEq_self] at H ⊢
    exact H
  exact gen _ _ _ _ _ _ _ _ hI hO hJ hM (by simp) (by simp) (by simp) (by simp) _ _
    (by simp [List.map_append, hI, hJ]) x _ _ _ _ _ _ _ _ _ _ key

end UnitalExtendedCalabiYau

end ChainFactorization
