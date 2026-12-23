import Canon.Lemmas.BMW.MarkovModel.Bratteli
import Canon.Lemmas.BMW.MarkovModel.OrthogonalRule
import Canon.Lemmas.BMW.MarkovModel.Symplectic
import Canon.Lemmas.BMW.MarkovModel.Walk
import Canon.Lemmas.Supplements.BMW.FusionEdges

/-!
# Row functions of diagrams and the fusion graph

The walk graphs of the orthogonal and of the symplectic series have functions of the rows as
vertices; the diagrams of these functions are the alcove diagrams.  Neighbours give the edges of the
fusion graph, and the vertices reached in `n` steps give its level `n`.

## Main results

* `BWMAlgebra.fusionAdj_symplectic`, `BWMAlgebra.fusionAdj_orthogonal`: the edges.
* `BWMAlgebra.isBratteliDiagram_fusion`: for a model with such a walk graph the Bratteli diagram
  of the levels is cut out of the fusion graph.
-/

namespace BWMAlgebra

open BMW BMW.DiagramRule Finset

variable {N : ℕ}

/-- The Young diagram of a decreasing function of the rows. -/
def rowsDiagram (f : Fin N → ℕ) (hf : Antitone f) : YoungDiagram where
  cells := univ.biUnion fun i : Fin N => ({(i : ℕ)} : Finset ℕ) ×ˢ range (f i)
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩ hc
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe, mem_product, mem_singleton, mem_range] at hc ⊢
    obtain ⟨k, -, rfl, hk⟩ := hc
    refine ⟨⟨i', lt_of_le_of_lt hi k.2⟩, mem_univ _, rfl, ?_⟩
    exact lt_of_le_of_lt hj (hk.trans_le (hf hi))

/-- The cells of the diagram of a function of the rows. -/
theorem mem_rowsDiagram {f : Fin N → ℕ} {hf : Antitone f} {c : ℕ × ℕ} :
    c ∈ rowsDiagram f hf ↔ ∃ h : c.1 < N, c.2 < f ⟨c.1, h⟩ := by
  rw [← YoungDiagram.mem_cells]
  simp only [rowsDiagram, mem_biUnion, mem_univ, true_and, mem_product, mem_singleton, mem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨hk ▸ k.2, ?_⟩
    rwa [show (⟨c.1, hk ▸ k.2⟩ : Fin N) = k from Fin.ext hk]
  · rintro ⟨h, h'⟩
    exact ⟨_, rfl, h'⟩

/-- The rows of the diagram. -/
theorem rowLen_rowsDiagram {f : Fin N → ℕ} (hf : Antitone f) {i : ℕ} (hi : i < N) :
    (rowsDiagram f hf).rowLen i = f ⟨i, hi⟩ := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_rowsDiagram]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩

/-- The columns of the diagram. -/
theorem lt_colLen_rowsDiagram {f : Fin N → ℕ} (hf : Antitone f) {i j : ℕ} :
    i < (rowsDiagram f hf).colLen j ↔ ∃ h : i < N, j < f ⟨i, h⟩ := by
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_rowsDiagram]

/-- The diagram has as many columns of length at most `N` as boxes in the first row. -/
theorem colLen_rowsDiagram_le {f : Fin N → ℕ} (hf : Antitone f) (j : ℕ) :
    (rowsDiagram f hf).colLen j ≤ N := by
  by_contra h
  obtain ⟨h', -⟩ := (lt_colLen_rowsDiagram hf).1 (not_le.1 h)
  exact lt_irrefl _ h'

/-- A diagram with at most `N` rows is the diagram of its rows. -/
theorem rowsDiagram_rowLen (lam : YoungDiagram) (h : lam.colLen 0 ≤ N) :
    rowsDiagram (fun i : Fin N => lam.rowLen i) (fun i j hij => lam.rowLen_anti i j hij) =
      lam := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  refine mem_rowsDiagram.trans ?_
  refine ⟨fun ⟨_, hj⟩ => YoungDiagram.mem_iff_lt_rowLen.2 hj, fun hc => ?_⟩
  refine ⟨lt_of_lt_of_le ?_ h, YoungDiagram.mem_iff_lt_rowLen.1 hc⟩
  exact YoungDiagram.mem_iff_lt_colLen.1 (lam.up_left_mem le_rfl (Nat.zero_le j) hc)

/-- The diagram of the empty function. -/
theorem rowsDiagram_zero (hf : Antitone (0 : Fin N → ℕ)) : rowsDiagram 0 hf = ⊥ := by
  ext c
  rw [YoungDiagram.mem_cells, mem_rowsDiagram]
  simp

/-- The number of cells is the size. -/
theorem card_rowsDiagram {f : Fin N → ℕ} (hf : Antitone f) :
    (rowsDiagram f hf).cells.card = size f := by
  simp only [rowsDiagram]
  rw [card_biUnion]
  · simp [size]
  · intro i _ j _ hij
    simp only [Function.onFun, disjoint_left, mem_product, mem_singleton]
    rintro c ⟨h, -⟩ ⟨h', -⟩
    exact hij (Fin.ext (h.symm.trans h'))

/-- Containment of diagrams is the order of the rows. -/
theorem rowsDiagram_le {f g : Fin N → ℕ} (hf : Antitone f) (hg : Antitone g) :
    rowsDiagram f hf ≤ rowsDiagram g hg ↔ f ≤ g := by
  refine ⟨fun h i => le_of_forall_lt fun j hj => ?_, fun h c hc => ?_⟩
  · obtain ⟨_, h'⟩ := mem_rowsDiagram.1
      (h (show ((i : ℕ), j) ∈ rowsDiagram f hf from mem_rowsDiagram.2 ⟨i.2, hj⟩))
    exact h'
  · obtain ⟨hi, hj⟩ := mem_rowsDiagram.1 hc
    exact mem_rowsDiagram.2 ⟨hi, hj.trans_le (h _)⟩

/-- One more cell is one more box in one row. -/
theorem le_and_size_iff {f g : Fin N → ℕ} :
    f ≤ g ∧ size g = size f + 1 ↔ ∃ i, g = addBox f i := by
  constructor
  · rintro ⟨hle, hs⟩
    obtain ⟨i, hi⟩ : ∃ i, f i < g i := by
      by_contra h
      push Not at h
      rw [le_antisymm h hle] at hs
      omega
    have hle' : ∀ w ∈ (univ : Finset (Fin N)), addBox f i w ≤ g w := fun w _ => by
      rcases eq_or_ne w i with rfl | hw
      · rw [addBox_same]; omega
      · rw [addBox_of_ne f hw]; exact hle w
    have heq : size (addBox f i) = size g := by rw [size_addBox, hs]
    exact ⟨i, funext fun w => (((sum_eq_sum_iff_of_le hle').1 heq) w (mem_univ w)).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨fun w => ?_, size_addBox f i⟩
    rcases eq_or_ne w i with rfl | hw
    · rw [addBox_same]; exact Nat.le_succ _
    · rw [addBox_of_ne f hw]

/-- The diagram of a vertex of a rule. -/
def vertexDiagram {l : ℕ} (R : DiagramRule N l) (a : R.Vertex) : YoungDiagram :=
  rowsDiagram a.1 (R.antitone a.2)

/-- Different vertices have different diagrams. -/
theorem vertexDiagram_injective {l : ℕ} (R : DiagramRule N l) :
    Function.Injective (vertexDiagram R) := fun a b h => Subtype.ext <| le_antisymm
  ((rowsDiagram_le (R.antitone a.2) (R.antitone b.2)).1 h.le)
  ((rowsDiagram_le (R.antitone b.2) (R.antitone a.2)).1 h.ge)

/-- The fusion edges are the steps of a rule whose vertices are the diagrams of the alcove, when the
steps leave out the exception. -/
theorem fusionAdj_iff {t : ClassicalGroup} {ℓ l : ℕ} (R : DiagramRule N l)
    (hP : ∀ lam, IsAlcoveDiagram t ℓ lam ↔ ∃ a : R.Vertex, vertexDiagram R a = lam)
    (hE : ∀ (a b : R.Vertex) i, b.1 = addBox a.1 i →
      (R.E a.1 b.1 ↔ ¬(t = .orthogonal 3 ∧ restrictedRow 3 (vertexDiagram R a) 0 = ℓ - 1 ∧
        restrictedRow 3 (vertexDiagram R b) 0 = ℓ - 1)))
    (lam mu : YoungDiagram) :
    FusionAdj t ℓ lam mu ↔
      ∃ a b : R.Vertex, b ∈ R.nbr a ∧ vertexDiagram R a = lam ∧ vertexDiagram R b = mu := by
  have hup : ∀ a b : R.Vertex, R.Up a b ↔ (vertexDiagram R a ≤ vertexDiagram R b ∧
      (vertexDiagram R b).card = (vertexDiagram R a).card + 1) ∧
      ¬(t = .orthogonal 3 ∧ restrictedRow 3 (vertexDiagram R a) 0 = ℓ - 1 ∧
        restrictedRow 3 (vertexDiagram R b) 0 = ℓ - 1) := by
    intro a b
    rw [vertexDiagram, vertexDiagram, rowsDiagram_le, YoungDiagram.card, YoungDiagram.card,
      card_rowsDiagram, card_rowsDiagram, le_and_size_iff]
    constructor
    · rintro ⟨i, hi, hE'⟩
      exact ⟨⟨i, hi⟩, (hE a b i hi).1 hE'⟩
    · rintro ⟨⟨i, hi⟩, hne⟩
      exact ⟨i, hi, (hE a b i hi).2 hne⟩
  rw [Supplements.fusionAdj_iff_alcove]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨a, rfl⟩ := (hP lam).1 h1
    obtain ⟨b, rfl⟩ := (hP mu).1 h2
    exact ⟨a, b, R.mem_nbr.2 (h3.imp (fun h => (hup a b).2 ⟨h, h4⟩)
      fun h => (hup b a).2 ⟨h, fun h' => h4 ⟨h'.1, h'.2.2, h'.2.1⟩⟩), rfl, rfl⟩
  · rintro ⟨a, b, hab, rfl, rfl⟩
    refine ⟨(hP _).2 ⟨a, rfl⟩, (hP _).2 ⟨b, rfl⟩, ?_⟩
    rcases R.mem_nbr.1 hab with h | h
    · exact ⟨Or.inl ((hup a b).1 h).1, ((hup a b).1 h).2⟩
    · exact ⟨Or.inr ((hup b a).1 h).1, fun h' => ((hup b a).1 h).2 ⟨h'.1, h'.2.2, h'.2.1⟩⟩

/-- The fusion edges of the symplectic series are the steps of its rule. -/
theorem fusionAdj_symplectic {k l : ℕ} (hk : 1 ≤ k) (hl : 2 * k < l) (he : Even l)
    (lam mu : YoungDiagram) :
    FusionAdj (.symplectic (2 * k)) l lam mu ↔
      ∃ a b : (Symplectic.rule k l hl).Vertex,
        b ∈ (Symplectic.rule k l _).nbr a ∧ vertexDiagram _ a = lam ∧ vertexDiagram _ b = mu := by
  refine fusionAdj_iff _ (fun lam => ?_) (fun a b i _ =>
    ⟨fun _ h => ClassicalGroup.symplectic_ne_orthogonal h.1, fun _ => trivial⟩) lam mu
  have hiff : IsAlcoveDiagram (.symplectic (2 * k)) l lam ↔
      2 * lam.colLen 0 ≤ 2 * k ∧ 2 * lam.rowLen 0 + 2 * k < l :=
    and_congr_right fun _ => by rw [if_pos he]
  rw [hiff]
  constructor
  · rintro ⟨hc, hr⟩
    exact ⟨⟨fun i => lam.rowLen i, fun i j hij => lam.rowLen_anti i j hij, fun i => by
      show 2 * (lam.rowLen i + k) < l
      have := lam.rowLen_anti 0 i (Nat.zero_le _); omega⟩, rowsDiagram_rowLen lam (by omega)⟩
  · rintro ⟨⟨f, hf, hb⟩, rfl⟩
    have := colLen_rowsDiagram_le hf 0
    refine ⟨by show 2 * (rowsDiagram f hf).colLen 0 ≤ _; omega, ?_⟩
    show 2 * (rowsDiagram f hf).rowLen 0 + 2 * k < l
    rw [rowLen_rowsDiagram hf hk]
    have := hb ⟨0, hk⟩
    omega

section Orthogonal

variable {m : ℕ} {f : Fin m → ℕ}

/-- The weight of the restriction, in rows of the diagram. -/
theorem restrictedRow_rowsDiagram (hf : Antitone f) (i : Fin (m / 2)) :
    restrictedRow m (rowsDiagram f hf) i = Orthogonal.weightRow f i := by
  have hi := (Orthogonal.lo i).2
  rw [Orthogonal.val_lo] at hi
  rw [restrictedRow, Orthogonal.weightRow, rowLen_rowsDiagram hf hi]
  have hrev : ((Orthogonal.lo i).rev : ℕ) = m - 1 - i := by
    rw [Fin.val_rev, Orthogonal.val_lo]; omega
  have h1 : f (Orthogonal.lo i).rev = 0 ↔ (rowsDiagram f hf).colLen 0 ≤ m - 1 - i := by
    rw [← hrev, ← not_lt, lt_colLen_rowsDiagram]
    exact ⟨fun h ⟨_, h'⟩ => (Nat.pos_iff_ne_zero.1 h') h,
      fun h => Nat.eq_zero_of_not_pos fun h' => h ⟨(Orthogonal.lo i).rev.2, h'⟩⟩
  have h2 : (i : ℕ) < (rowsDiagram f hf).colLen 0 ↔ 0 < f ⟨i, hi⟩ := by
    rw [lt_colLen_rowsDiagram]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
  have hle := colLen_rowsDiagram_le hf 0
  change (if _ then f (Orthogonal.lo i) else 0) = _
  have := i.2
  by_cases h : f (Orthogonal.lo i).rev = 0
  · have hc := h1.1 h
    rw [if_pos h]
    by_cases h0 : 0 < f ⟨i, hi⟩
    · rw [if_pos (by have := h2.2 h0; omega)]
    · rw [if_neg (fun hlt => h0 (h2.1 (by omega)))]
      exact (Nat.eq_zero_of_not_pos h0).symm
  · rw [if_neg h, if_neg]
    have := (not_congr h1).1 h
    omega

/-- Beyond the middle the restricted weight vanishes. -/
theorem restrictedRow_eq_zero (lam : YoungDiagram) {i : ℕ} (hi : m / 2 ≤ i) :
    restrictedRow m lam i = 0 :=
  if_neg (by omega)

/-- The condition on the first two columns, in rows. -/
theorem colLen_add_colLen_le_iff (hf : Antitone f) :
    (rowsDiagram f hf).colLen 0 + (rowsDiagram f hf).colLen 1 ≤ m ↔
      ∀ i, 2 ≤ f i → f i.rev = 0 := by
  have hle := colLen_rowsDiagram_le hf 0
  constructor
  · intro h i hi
    have h1 : (i : ℕ) < (rowsDiagram f hf).colLen 1 :=
      (lt_colLen_rowsDiagram hf).2 ⟨i.2, hi⟩
    by_contra h0
    have h2 : (i.rev : ℕ) < (rowsDiagram f hf).colLen 0 :=
      (lt_colLen_rowsDiagram hf).2 ⟨i.rev.2, Nat.pos_of_ne_zero h0⟩
    rw [Fin.val_rev] at h2
    omega
  · intro h
    by_contra hc
    obtain ⟨hi, hfi⟩ := (lt_colLen_rowsDiagram hf (i := (rowsDiagram f hf).colLen 1 - 1)
      (j := 1)).1 (by omega)
    have h0 := h ⟨_, hi⟩ hfi
    obtain ⟨hr, hfr⟩ := (lt_colLen_rowsDiagram hf
      (i := ((⟨_, hi⟩ : Fin m).rev : ℕ)) (j := 0)).1 (by rw [Fin.val_rev]; simp only []; omega)
    exact (Nat.pos_iff_ne_zero.1 hfr) h0

/-- The alcove diagrams of `O(m)` are the diagrams of the allowed functions of the rows. -/
theorem isAlcoveDiagram_rowsDiagram_iff (hm : 3 ≤ m) {l : ℕ} (hf : Antitone f) :
    IsAlcoveDiagram (.orthogonal m) l (rowsDiagram f hf) ↔ Orthogonal.Allowed m l f := by
  show _ ∧ _ ↔ _
  rw [colLen_add_colLen_le_iff hf]
  have h0 : restrictedRow m (rowsDiagram f hf) 0 = Orthogonal.weightRow f ⟨0, by omega⟩ :=
    restrictedRow_rowsDiagram hf ⟨0, by omega⟩
  constructor
  · rintro ⟨hcol, hw⟩
    refine ⟨hf, hcol, fun i j hij => ?_, fun i => ?_⟩
    · have key : ∀ {i j : Fin (m / 2)}, i < j →
          Orthogonal.weightRow f i + Orthogonal.weightRow f j + m < l + 3 := by
        intro i j hij
        have hij' : (i : ℕ) < j := hij
        have h1 : restrictedRow m (rowsDiagram f hf) 1 =
            Orthogonal.weightRow f ⟨1, by have := j.2; omega⟩ :=
          restrictedRow_rowsDiagram hf ⟨1, by have := j.2; omega⟩
        have := Orthogonal.weightRow_anti hf
          (show (⟨0, by omega⟩ : Fin (m / 2)) ≤ i from Nat.zero_le _)
        have := Orthogonal.weightRow_anti hf (show (⟨1, by have := j.2; omega⟩ : Fin (m / 2)) ≤ j
          from (by omega : 1 ≤ (j : ℕ)))
        omega
      rcases lt_or_gt_of_ne hij with h | h
      · exact key h
      · have := key h; omega
    · have := Orthogonal.weightRow_anti hf
        (show (⟨0, by omega⟩ : Fin (m / 2)) ≤ i from Nat.zero_le _)
      omega
  · rintro ⟨-, hcol, hpair, hone⟩
    refine ⟨hcol, ?_⟩
    by_cases h2 : 1 < m / 2
    · have h1 : restrictedRow m (rowsDiagram f hf) 1 = Orthogonal.weightRow f ⟨1, h2⟩ :=
        restrictedRow_rowsDiagram hf ⟨1, h2⟩
      have := hpair ⟨0, by omega⟩ ⟨1, h2⟩ (by simp [Fin.ext_iff])
      omega
    · have h1 : restrictedRow m (rowsDiagram f hf) 1 = 0 := restrictedRow_eq_zero _ (by omega)
      have := hone ⟨0, by omega⟩
      omega

/-- The alcove diagrams of `O(m)` are the diagrams of the vertices of its rule. -/
theorem isAlcoveDiagram_iff_exists_vertexDiagram {l : ℕ} (hm : 3 ≤ m) (hl : m + 1 ≤ l)
    (lam : YoungDiagram) : IsAlcoveDiagram (.orthogonal m) l lam ↔
      ∃ a : (Orthogonal.rule m l hm hl).Vertex, vertexDiagram _ a = lam := by
  constructor
  · intro h
    have hN : lam.colLen 0 ≤ m := by have := h.1; omega
    refine ⟨⟨fun i => lam.rowLen i, (isAlcoveDiagram_rowsDiagram_iff hm
      (fun i j hij => lam.rowLen_anti i j hij)).1 ?_⟩, rowsDiagram_rowLen lam hN⟩
    rwa [rowsDiagram_rowLen lam hN]
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact (isAlcoveDiagram_rowsDiagram_iff hm hf.1).2 hf

/-- The fusion edges of the orthogonal series are the steps of its rule. -/
theorem fusionAdj_orthogonal {l : ℕ} (hm : 3 ≤ m) (hl : m + 1 ≤ l) (lam mu : YoungDiagram) :
    FusionAdj (.orthogonal m) l lam mu ↔
      ∃ a b : (Orthogonal.rule m l hm hl).Vertex, b ∈ (Orthogonal.rule m l hm hl).nbr a ∧
        vertexDiagram _ a = lam ∧ vertexDiagram _ b = mu := by
  refine fusionAdj_iff _ (isAlcoveDiagram_iff_exists_vertexDiagram hm hl) (fun a b i _ => ?_) lam mu
  rw [ClassicalGroup.orthogonal_inj]
  show (m = 3 → ∀ u : Fin (m / 2), Orthogonal.weightRow a.1 u + 1 = l →
    Orthogonal.weightRow b.1 u + 1 ≠ l) ↔ _
  by_cases h3 : m = 3
  · subst h3
    have hu : ∀ u : Fin (3 / 2), u = ⟨0, by omega⟩ := fun u => Fin.ext (by have := u.2; omega)
    have ha : restrictedRow 3 (rowsDiagram a.1 a.2.1) 0 =
        Orthogonal.weightRow a.1 ⟨0, by omega⟩ := restrictedRow_rowsDiagram a.2.1 ⟨0, by omega⟩
    have hb : restrictedRow 3 (rowsDiagram b.1 b.2.1) 0 =
        Orthogonal.weightRow b.1 ⟨0, by omega⟩ := restrictedRow_rowsDiagram b.2.1 ⟨0, by omega⟩
    refine ⟨fun h h' => ?_, fun h _ u h1 h2 => h ⟨rfl, ?_, ?_⟩⟩
    · obtain ⟨-, h1, h2⟩ := h'
      change restrictedRow 3 (rowsDiagram a.1 a.2.1) 0 = l - 1 at h1
      change restrictedRow 3 (rowsDiagram b.1 b.2.1) 0 = l - 1 at h2
      exact h rfl ⟨0, by omega⟩ (by omega) (by omega)
    · show restrictedRow 3 (rowsDiagram a.1 a.2.1) 0 = l - 1
      rw [hu u] at h1; omega
    · show restrictedRow 3 (rowsDiagram b.1 b.2.1) 0 = l - 1
      rw [hu u] at h2; omega
  · exact ⟨fun _ h' => h3 h'.1, fun _ h => absurd h h3⟩

end Orthogonal

/-- The Bratteli diagram of the levels of a model is given by the levels of the fusion graph,
when the diagrams of the vertices identify its walk graph with the fusion graph. -/
theorem isBratteliDiagram_fusion {t : ClassicalGroup} {l : ℕ} {r q : ℂˣ} {B : Type*} [Ring B]
    [Algebra ℂ B] (M : MarkovModel r q B) (Γ : WalkGraph r q) (hx : loop r q ≠ 0) (hη : eta q ≠ 0)
    (φ : Γ.V → YoungDiagram) (hφ : Function.Injective φ) (h0 : φ Γ.root = ⊥)
    (hadj : ∀ lam mu, FusionAdj t l lam mu ↔ ∃ a b, b ∈ Γ.nbr a ∧ φ a = lam ∧ φ b = mu) :
    Subfactor.IsBratteliDiagram M.level (fusionLevel t l)
      (fun lam mu => {nu | FusionAdj t l lam nu}.indicator (fun _ => 1) mu) := by
  classical
  refine M.isBratteliDiagram_level Γ hx hη hφ (fun n => ?_) fun a b => ?_
  · induction n with
    | zero =>
      ext lam
      refine ⟨fun hl => ⟨Γ.root, ⟨(Γ.deg_root).le, by rw [Γ.deg_root]⟩, h0.trans hl.symm⟩, ?_⟩
      rintro ⟨a, ha, rfl⟩
      rw [Γ.eq_root_of_deg (Nat.le_zero.1 ha.1)]
      exact h0
    | succ n ih =>
      ext mu
      simp only [fusionLevel, ih, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨lam, ⟨a, ha, rfl⟩, hab⟩
        obtain ⟨a', b, hb, hae, rfl⟩ := (hadj _ _).1 hab
        obtain rfl := hφ hae
        exact ⟨b, ha.nbr hb, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨w⟩ := Γ.exists_walk hx hb
        cases w with
        | cons w' _ hab => exact ⟨_, ⟨_, w'.reach, rfl⟩, (hadj _ _).2 ⟨_, _, hab, rfl, rfl⟩⟩
  · have hiff : φ b ∈ {nu | FusionAdj t l (φ a) nu} ↔ b ∈ Γ.nbr a := by
      refine ⟨fun hmem => ?_, fun hab => (hadj _ _).2 ⟨a, b, hab, rfl, rfl⟩⟩
      obtain ⟨a', b', h', ha, hb⟩ := (hadj _ _).1 hmem
      exact hφ ha ▸ hφ hb ▸ h'
    simp only [Set.indicator_apply, hiff]

end BWMAlgebra
