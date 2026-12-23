import Canon.FactorizationHomology.Models.CubeEmbeddings
import Canon.FactorizationHomology.Models.CubeFirstLabel

/-!
# The first label along framed embeddings of intervals

A framed embedding of intervals in intervals pushes labels forward: an interval of the target
gets the label of the leftmost labelled interval that it receives, an interval being placed at
the image of its middle.  For rectilinear embeddings this is the algebra of the first label.
Since embeddings joined by a path place the intervals in the same order, and every embedding of
intervals in intervals is joined to a rectilinear one, the rule respects composition of all
framed embeddings.

## Main definitions and results

* `FactorizationHomology.FirstLabel.pushLabels`: the rule.
* `FactorizationHomology.FirstLabel.pushLabels_eq_of_joined`: it depends only on the path class.
* `FactorizationHomology.FirstLabel.pushLabels_id`, `pushLabels_comp`: it is functorial.
* `FactorizationHomology.FirstLabel.pushLabels_eq_cubesFunctor`: on rectilinear embeddings it is
  the algebra.
-/

open CategoryTheory Topology InfinityCat
open scoped unitInterval

namespace FactorizationHomology

namespace FirstLabel

noncomputable section

open scoped Classical

variable {k l m : ℕ}

/-- The place of an interval of the source in its target interval: the image of its middle. -/
def place (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l)) (i : Fin k) : ℝ :=
  ((φ.map (i, middle)).2 : Fin 1 → ℝ) 0

/-- The labels of the intervals that an embedding sends into the interval `d`. -/
def received (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l)) (c : Fin k → Option Bool) (d : Fin l)
    (i : Fin k) : Option Bool :=
  if (φ.map (i, middle)).1 = d then c i else none

/-- The labels pushed forward along an embedding of intervals in intervals. -/
def pushLabels (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l)) (c : Fin k → Option Bool)
    (d : Fin l) : Option Bool :=
  firstLabel (place φ) (received φ c d)

theorem fst_map_eq_of_received_ne_none {φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l)}
    {c : Fin k → Option Bool} {d : Fin l} {i : Fin k} (h : received φ c d i ≠ none) :
    (φ.map (i, middle)).1 = d :=
  by_contra fun hn => h (if_neg hn)

/-- Two intervals at the same place of the same interval are equal. -/
theorem eq_of_place_eq (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l)) {i i' : Fin k}
    (hd : (φ.map (i, middle)).1 = (φ.map (i', middle)).1) (h : place φ i = place φ i') : i = i' :=
  (Prod.mk.inj (φ.injective_map (Prod.ext hd (Subtype.ext (funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact h))))).1

theorem isSeparated_received (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l))
    (c : Fin k → Option Bool) (d : Fin l) : IsSeparated (place φ) (received φ c d) :=
  fun i i' hi hi' h => by
    rw [eq_of_place_eq φ ((fst_map_eq_of_received_ne_none hi).trans
      (fst_map_eq_of_received_ne_none hi').symm) h]

/-- An interval that is the only labelled one received by `d` gives its label to `d`. -/
theorem pushLabels_eq_of_only (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l))
    (c : Fin k → Option Bool) (i : Fin k) (h : ∀ i', i' ≠ i →
      (φ.map (i', middle)).1 = (φ.map (i, middle)).1 → c i' = none) :
    pushLabels φ c (φ.map (i, middle)).1 = c i := by
  refine (firstLabel_single (p := i) fun i' hi' => ?_).trans (if_pos rfl)
  by_cases hd : (φ.map (i', middle)).1 = (φ.map (i, middle)).1
  · exact (if_pos hd).trans (h i' hi' hd)
  · exact if_neg hd

/-- The identity does not change the labels. -/
theorem pushLabels_id (c : Fin k → Option Bool) :
    pushLabels (Emb1.id (Sum.inl k : Piece 1)) c = c :=
  funext fun d => pushLabels_eq_of_only (Emb1.id _) c d fun _ h h' => absurd h' h

/-- Embeddings joined by a path push labels forward in the same way. -/
theorem pushLabels_eq_of_joined {φ φ' : Emb1 (Sum.inl k : Piece 1) (Sum.inl l)}
    (h : Joined φ φ') : pushLabels φ = pushLabels φ' := by
  obtain ⟨γ⟩ := h
  funext c d
  have hval : ∀ i : Fin k, Continuous fun t : I => (γ t).map (i, middle) := fun i =>
    (continuous_eval_const (i, middle)).comp ((Emb1.continuous_map _ _).comp γ.continuous)
  have hfst : ∀ (i : Fin k) (s t : I), ((γ s).map (i, middle)).1 = ((γ t).map (i, middle)).1 :=
    fun i s t => ((IsLocallyConstant.iff_continuous _).2
      (continuous_fst.comp (hval i))).apply_eq_of_preconnectedSpace s t
  have hrec : ∀ i, received φ' c d i = received φ c d i := fun i => by
    have h1 := hfst i 0 1
    rw [γ.source, γ.target] at h1
    simp only [received, h1]
  refine (firstLabel_congr id hrec (fun i _ => ⟨i, rfl⟩) (fun i i' hi hi' => ?_)
    (isSeparated_received φ c d)).symm
  by_cases hii : i = i'
  · subst hii
    exact iff_of_true le_rfl le_rfl
  let δ : I → ℝ := fun t => place (γ t) i - place (γ t) i'
  have hδ : Continuous δ :=
    ((continuous_apply 0).comp (continuous_subtype_val.comp (continuous_snd.comp (hval i)))).sub
      ((continuous_apply 0).comp (continuous_subtype_val.comp (continuous_snd.comp (hval i'))))
  have hne : ∀ t, δ t ≠ 0 := fun t h0 => by
    have e1 := hfst i t 0
    have e2 := hfst i' t 0
    rw [γ.source] at e1 e2
    exact hii (eq_of_place_eq (γ t) (e1.trans ((fst_map_eq_of_received_ne_none hi).trans
      ((fst_map_eq_of_received_ne_none hi').symm.trans e2.symm))) (sub_eq_zero.1 h0))
  have hsign : ∀ s t, δ s ≤ 0 → δ t ≤ 0 := fun s t hs => by
    by_contra ht
    obtain ⟨v, hv⟩ := intermediate_value_univ s t hδ ⟨hs, (not_le.1 ht).le⟩
    exact hne v hv
  simp only [id]
  rw [← sub_nonpos, ← sub_nonpos (b := place φ' i')]
  have e0 : δ 0 = place φ i - place φ i' := by simp only [δ, γ.source]
  have e1 : δ 1 = place φ' i - place φ' i' := by simp only [δ, γ.target]
  rw [← e0, ← e1]
  exact ⟨hsign 0 1, hsign 1 0⟩

/-- A rectilinear embedding of unions of intervals, as a morphism of families of intervals. -/
def rectHom (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l)) (h : φ.IsRect) :
    RectFam.cubes.{1} (n := 1) (fun _ : Fin 1 => k) ⟶ RectFam.cubes fun _ : Fin 1 => l :=
  ⟨FrFam.singleHom φ, fun _ => h⟩

/-- On rectilinear embeddings the rule is the algebra of the first label. -/
theorem pushLabels_eq_cubesFunctor (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l)) (h : φ.IsRect)
    (c : Fin k → Option Bool) :
    (cubesFunctor.map (rectHom φ h)).map (0 : Fin 1) (fun _ _ => c) = pushLabels φ c := by
  funext d
  change firstLabel (centre (rectHom φ h).1) (labels (rectHom φ h).1 ⟨(0 : Fin 1), d⟩
    fun _ _ => c) = _
  let e : Fin k → Intervals (RectFam.cubesFam.{1} (n := 1) fun _ : Fin 1 => k) :=
    fun i => ⟨(0 : Fin 1), i⟩
  have ht : ∀ i, target (rectHom φ h).1 (e i) =
      some ⟨(0 : Fin 1), (φ.map (i, middle)).1⟩ := fun _ => rfl
  refine firstLabel_congr (pos := place φ) e (fun i => ?_) (fun p _ => ?_) (fun _ _ _ _ => Iff.rfl)
    (isSeparated_received φ c d)
  · by_cases hi : (φ.map (i, middle)).1 = d
    · exact (labels_of_target ((ht i).trans (by rw [hi]))).trans (if_pos hi).symm
    · exact (labels_of_target_ne fun hn =>
        hi (eq_of_heq (Sigma.mk.inj (Option.some.inj ((ht i).symm.trans hn))).2)).trans
          (if_neg hi).symm
  · obtain ⟨j, i⟩ := p
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨i, rfl⟩

theorem pushLabels_comp_rect (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l))
    (ψ : Emb1 (Sum.inl l : Piece 1) (Sum.inl m)) (hφ : φ.IsRect) (hψ : ψ.IsRect) :
    pushLabels (ψ.comp φ) = pushLabels ψ ∘ pushLabels φ := by
  funext c
  have hψφ : (ψ.comp φ).IsRect := IsRectPair.comp hφ hψ
  have hh : rectHom (ψ.comp φ) hψφ = rectHom φ hφ ≫ rectHom ψ hψ :=
    Subtype.ext (FrFam.singleHom_comp φ ψ)
  have key : ∀ (u : cubesFunctor.obj (RectFam.cubes.{1} (n := 1) fun _ : Fin 1 => k) ⟶
      cubesFunctor.obj (RectFam.cubes fun _ : Fin 1 => m)),
      u = cubesFunctor.map (rectHom φ hφ) ≫ cubesFunctor.map (rectHom ψ hψ) →
        u.map (0 : Fin 1) (fun _ _ => c) = (cubesFunctor.map (rectHom ψ hψ)).map (0 : Fin 1)
          (fun j _ => (cubesFunctor.map (rectHom φ hφ)).map (0 : Fin 1) fun _ _ => c) := by
    rintro _ rfl
    refine (TypeProd.comp_map _ _ _ _).trans ?_
    refine congrArg ((cubesFunctor.map (rectHom ψ hψ)).map (0 : Fin 1))
      (funext fun (j : Fin 1) => funext fun _ => ?_)
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  exact (pushLabels_eq_cubesFunctor _ hψφ c).symm.trans
    ((key _ ((congrArg cubesFunctor.map hh).trans (cubesFunctor.map_comp _ _))).trans
      ((congrArg (fun z => (cubesFunctor.map (rectHom ψ hψ)).map (0 : Fin 1) fun _ _ => z)
        (pushLabels_eq_cubesFunctor φ hφ c)).trans (pushLabels_eq_cubesFunctor ψ hψ _)))

/-- Labels pushed forward along a composite are pushed forward in two steps. -/
theorem pushLabels_comp (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l))
    (ψ : Emb1 (Sum.inl l : Piece 1) (Sum.inl m)) :
    pushLabels (ψ.comp φ) = pushLabels ψ ∘ pushLabels φ := by
  obtain ⟨ρ, hρ, hj⟩ := φ.exists_isRect_joined
  obtain ⟨τ, hτ, hj'⟩ := ψ.exists_isRect_joined
  have h : Joined (ψ.comp φ) (τ.comp ρ) :=
    (hj'.prod hj).map (f := fun p => p.1.comp p.2) (Emb1.continuous_comp _ _ _)
  rw [pushLabels_eq_of_joined h, pushLabels_eq_of_joined hj, pushLabels_eq_of_joined hj',
    pushLabels_comp_rect ρ τ hρ hτ]

/-- Of two labelled intervals in one interval the left one gives the label: the product is not commutative. -/
theorem pushLabels_two (φ : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1))
    (hlt : place φ 0 < place φ 1) (a b : Bool) :
    pushLabels φ ![some a, some b] 0 = some a := by
  have hr : ∀ i, received φ ![some a, some b] 0 i = ![some a, some b] i := fun i =>
    if_pos (Subsingleton.elim _ _)
  refine (firstLabel_eq (p := (0 : Fin 2)) ⟨by rw [hr]; simp, fun i _ => ?_⟩
    (isSeparated_received φ _ 0)).trans (hr 0)
  fin_cases i
  · exact le_rfl
  · exact hlt.le

end

end FirstLabel

end FactorizationHomology
