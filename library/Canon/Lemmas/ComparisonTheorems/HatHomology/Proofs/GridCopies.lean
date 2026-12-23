/-
Lemmas only: the tilde groups of a grid diagram of a link are its hat groups with copies.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.CollapsedTilde
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.GridBidegrees

/-!
# Tilde groups and hat groups of a link

On a grid diagram with `r` columns more than its link has components, the tilde groups are the hat
groups with `r` copies along the diagonals of the Maslov and the Alexander grading.  The groups are
finitely generated and vanish in low gradings, so copies cancel, and the tilde groups determine the
hat groups.

## Main results

* `ComparisonTheorems.HatHomology.nonempty_tildeGroup_addEquiv_copiedGroup`: tilde groups from hat groups.
* `ComparisonTheorems.HatHomology.nonempty_addEquiv_hatGroup_of_copies`: families that have, with copies,
  the tilde groups.
-/

open Function FarFloer.Signs FurtherNotions.SignedKnotFloer
open _root_.Grid (Diagram SignAssignment)

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- **Copies that go up**, one for each subset of a set, are copies that go down from the top. -/
theorem nonempty_pi_subsets_addEquiv {α : Type*} {X : Finset α} {r : ℕ} (hX : X.card = r)
    (M : ℤ → Type) [∀ b, AddCommGroup (M b)] (b : ℤ) :
    Nonempty ((∀ T : {T : Finset α // T ⊆ X}, M (b + T.1.card)) ≃+
      copiedGroup (fun b => M (b + r)) r b) := by
  classical
  let φ : Fin r ≃ X := (Fintype.equivFinOfCardEq (by simp [hX])).symm
  let ψ : Fin r ↪ α := φ.toEmbedding.trans (Embedding.subtype _)
  have hψ : Finset.univ.map ψ = X := by
    rw [← Finset.map_map, Finset.map_univ_equiv]
    exact Finset.attach_map_val
  let e : Finset (Fin r) → {T : Finset α // T ⊆ X} :=
    fun s => ⟨sᶜ.map ψ, hψ ▸ Finset.map_subset_map.2 (Finset.subset_univ _)⟩
  have he : Bijective e := by
    refine ⟨fun s t h => compl_injective (Finset.map_injective _ (congrArg Subtype.val h)),
      fun ⟨T, hT⟩ => ?_⟩
    obtain ⟨u, -, rfl⟩ := Finset.subset_map_iff.1 (hψ ▸ hT)
    exact ⟨uᶜ, Subtype.ext (by simp [e])⟩
  refine ⟨(LinearEquiv.piCongrLeft ℤ (fun T : {T : Finset α // T ⊆ X} => M (b + T.1.card))
    (Equiv.ofBijective e he)).symm.toAddEquiv.trans
      (AddEquiv.piCongrRight fun s => levelCongr M ?_)⟩
  have h : s.card ≤ r := by simpa using s.card_le_univ
  simp only [Equiv.ofBijective_apply, e, Finset.card_map, Finset.card_compl, Fintype.card_fin]
  omega

/-- **Copies of copies.** -/
theorem nonempty_copiedGroup_add (M : ℤ → Type) [∀ b, AddCommGroup (M b)] (r s : ℕ) (b : ℤ) :
    Nonempty (copiedGroup M (r + s) b ≃+ copiedGroup (copiedGroup M r) s b) := by
  induction s generalizing b with
  | zero => exact ⟨(nonempty_copiedGroup_zero (copiedGroup M r) b).some.symm⟩
  | succ s ih =>
    exact ⟨(nonempty_copiedGroup_succ M (r + s) b).some.trans
      (((ih b).some.prodCongr (ih (b - 1)).some).trans
        (nonempty_copiedGroup_succ (copiedGroup M r) s b).some.symm)⟩

/-- Isomorphic families have isomorphic copies. -/
theorem nonempty_copiedGroup_congr {M N : ℤ → Type} [∀ b, AddCommGroup (M b)]
    [∀ b, AddCommGroup (N b)] (h : ∀ b, Nonempty (M b ≃+ N b)) (r : ℕ) (b : ℤ) :
    Nonempty (copiedGroup M r b ≃+ copiedGroup N r b) :=
  ⟨AddEquiv.piCongrRight fun s => (h (b - s.card)).some⟩

variable {n : ℕ} (G : Diagram n) (S : SignAssignment n)
  (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})

/-- The group `KnotFloer.hatHomology G S u d i` is zero unless its Maslov grading `d` is an integer
plus `(l - 1) / 2`. -/
theorem subsingleton_hatHomology {d : ℚ}
    (hd : ∀ m : ℤ, (m : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 ≠ d) (i : ℤ) :
    Subsingleton (KnotFloer.hatHomology G S u d i) :=
  have : IsEmpty {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)} :=
    ⟨fun p => hd _ p.2.1⟩
  ⟨fun _ _ => DFinsupp.ext fun p => isEmptyElim p⟩

/-- The columns that are not chosen. -/
theorem card_compl_image_choice {r : ℕ} (hr : Fintype.card G.Component + r = n) :
    (Finset.univ.image u.1)ᶜ.card = r := by
  classical
  have hinj : Injective u.1 := fun c c' h => by rw [← u.2 c, ← u.2 c', h]
  rw [Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Tilde groups are hat groups with copies.**  If the diagram has `r` columns more than its link
has components, its tilde groups are the hat groups with `r` copies. -/
theorem nonempty_tildeGroup_addEquiv_copiedGroup {r : ℕ} (hr : Fintype.card G.Component + r = n)
    (b : ℤ × ℤ) : Nonempty (tildeGroup G S b ≃+
      copiedGroup (fun k => hatGroup G S u (b + (k + r, k + r))) r 0) := by
  obtain ⟨e₁⟩ := nonempty_tildeGroup_addEquiv_pi G S u b
  obtain ⟨e₂⟩ := nonempty_pi_subsets_addEquiv (card_compl_image_choice G u hr)
    (fun k => hatGroup G S u (b + (k, k))) 0
  exact ⟨e₁.trans ((AddEquiv.piCongrRight fun T =>
    AddEquiv.cast (M := hatGroup G S u) (by rw [zero_add])).trans e₂)⟩

/-- A hat group is a quotient of the tilde group with the same gradings. -/
theorem exists_surjective_tildeGroup (b : ℤ × ℤ) :
    ∃ f : tildeGroup G S b →+ hatGroup G S u b, Surjective f := by
  classical
  obtain ⟨e⟩ := nonempty_tildeGroup_addEquiv_pi G S u b
  let T₀ : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u.1)ᶜ} := ⟨∅, Finset.empty_subset _⟩
  let e₀ := AddEquiv.cast (M := hatGroup G S u)
    (show b + ((T₀.1.card : ℤ), (T₀.1.card : ℤ)) = b by simp [T₀])
  exact ⟨e₀.toAddMonoidHom.comp ((Pi.evalAddMonoidHom _ T₀).comp e.toAddMonoidHom),
    e₀.surjective.comp ((surjective_eval T₀).comp e.surjective)⟩

/-- The hat groups are finitely generated. -/
theorem fg_hatGroup (b : ℤ × ℤ) : AddGroup.FG (hatGroup G S u b) := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_tildeGroup G S u b
  have : AddGroup.FG (tildeGroup G S b) := Module.Finite.iff_addGroup_fg.1 inferInstance
  exact AddGroup.fg_of_surjective hf

/-- A hat group is zero when no generator has its pair of gradings. -/
theorem subsingleton_hatGroup {b : ℤ × ℤ}
    (hb : ∀ x, (G.maslov x, G.totalAlexander x) ≠ b) : Subsingleton (hatGroup G S u b) := by
  obtain ⟨f, hf⟩ := exists_surjective_tildeGroup G S u b
  have hs : {x | (G.maslov x, G.totalAlexander x) = b} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 hb
  have ht : Subsingleton (tildeGroup G S b) := by
    refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨⟨v, -, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hv' : v ∈ Finsupp.supported ℤ ℤ {x | (G.maslov x, G.totalAlexander x) = b} := hv
    rw [hs, Finsupp.supported_empty, Submodule.mem_bot] at hv'
    subst hv'
    rfl
  exact hf.subsingleton

/-- The hat groups vanish in low Alexander gradings. -/
theorem exists_forall_lt_subsingleton_hatGroup :
    ∃ a : ℤ, ∀ b : ℤ × ℤ, b.2 < a → Subsingleton (hatGroup G S u b) := by
  obtain ⟨a, ha⟩ := (Set.finite_range fun x => G.totalAlexander x).bddBelow
  exact ⟨a, fun b hb => subsingleton_hatGroup G S u fun x hx => by
    have h : a ≤ G.totalAlexander x := ha ⟨x, rfl⟩
    have hx' : G.totalAlexander x = b.2 := congrArg Prod.snd hx
    omega⟩

/-- **A family with copies of the tilde groups is the family of the hat groups.**  If a family has
with `r + s` copies the tilde groups with `s` copies, up to a shift, it is the family of the hat
groups, up to a shift. -/
theorem nonempty_addEquiv_hatGroup_of_copies {M : ℤ × ℤ → Type} [∀ b, AddCommGroup (M b)] {r s : ℕ}
    (hr : Fintype.card G.Component + r = n) {c : ℤ × ℤ}
    (h : ∀ b, Nonempty (copiedGroup (fun k => M (b + (k, k))) (r + s) 0 ≃+
      copiedGroup (fun k => tildeGroup G S (b + c + (k, k))) s 0)) (b : ℤ × ℤ) :
    Nonempty (M b ≃+ hatGroup G S u (b + c + ((r : ℤ), (r : ℤ)))) := by
  obtain ⟨a, ha⟩ := exists_forall_lt_subsingleton_hatGroup G S u
  refine ⟨(nonempty_addEquiv_of_copiedGroup_diagonal
    (M := fun b => hatGroup G S u (b + c + ((r : ℤ), (r : ℤ)))) (N := M)
    (fun b => fg_hatGroup G S u _) (a := a - c.2 - r)
    (fun b hb => ha _ (by simp only [Prod.snd_add]; omega)) (n := r + s) (fun b => ?_)
      b).some.symm⟩
  obtain ⟨e₁⟩ := nonempty_copiedGroup_add
    (fun k => hatGroup G S u (b + (k, k) + c + ((r : ℤ), (r : ℤ)))) r s 0
  obtain ⟨e₂⟩ := nonempty_copiedGroup_congr
    (M := copiedGroup (fun k => hatGroup G S u (b + (k, k) + c + ((r : ℤ), (r : ℤ)))) r)
    (N := fun k => tildeGroup G S (b + c + (k, k))) (fun k =>
      ⟨(copiesCongr (hatGroup G S u) fun t => by ext <;> simp <;> ring).trans
        (nonempty_tildeGroup_addEquiv_copiedGroup G S u hr (b + c + (k, k))).some.symm⟩) s 0
  exact ⟨e₁.trans (e₂.trans (h b).some.symm)⟩

end ComparisonTheorems.HatHomology

end
