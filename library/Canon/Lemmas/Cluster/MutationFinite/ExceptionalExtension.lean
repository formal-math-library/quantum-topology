import Canon.Lemmas.Cluster.MutationFinite.Extension.EightAffine
import Canon.Lemmas.Cluster.MutationFinite.Extension.EightE
import Canon.Lemmas.Cluster.MutationFinite.Extension.EightElliptic
import Canon.Lemmas.Cluster.MutationFinite.Extension.NineAffine
import Canon.Lemmas.Cluster.MutationFinite.Extension.NineElliptic
import Canon.Lemmas.Cluster.MutationFinite.Extension.SevenAffine
import Canon.Lemmas.Cluster.MutationFinite.Extension.SevenE
import Canon.Lemmas.Cluster.MutationFinite.Extension.SevenX
import Canon.Lemmas.Cluster.MutationFinite.Extension.SixE
import Canon.Lemmas.Cluster.MutationFinite.Extension.SixX
import Canon.Lemmas.Cluster.MutationFinite.Extension.TenElliptic
import Canon.Lemmas.Cluster.MutationFinite.Growth

/-!
# Matrices that contain an exceptional quiver

A connected skew-symmetric matrix whose class is bounded by two and contains a representative of
an exceptional type is itself, up to mutation and relabelling, of exceptional type.  The types
are climbed one vertex at a time, by the certificates for their one-vertex extensions.
-/

namespace Cluster.Quiv

/-- The exceptional types with one more vertex that a type can grow into. -/
def nextTypes : ExceptionalType → List ExceptionalType
  | .E₆ => [.E₇, .affineE₆]
  | .X₆ => [.X₇]
  | .E₇ => [.E₈, .affineE₇]
  | .affineE₆ => [.affineE₇, .ellipticE₆]
  | .X₇ => []
  | .E₈ => [.affineE₈]
  | .affineE₇ => [.affineE₈, .ellipticE₇]
  | .ellipticE₆ => []
  | .affineE₈ => [.ellipticE₈]
  | .ellipticE₇ => []
  | .ellipticE₈ => []

/-- The types that a type grows into have one more vertex. -/
theorem rank_of_mem_nextTypes {t t' : ExceptionalType} (h : t' ∈ nextTypes t) :
    t'.rank = t.rank + 1 := by
  cases t <;> simp [nextTypes] at h <;> rcases h with rfl | rfl <;> rfl

/-- For every type there is a correct certificate for its one-vertex extensions. -/
theorem exists_check_nextTypes (t : ExceptionalType) :
    ∃ T : ExtTree, T.check (repRows t) t.rank (nextTypes t) [] = true :=
  match t with
  | .E₆ => ⟨_, check_extTreeSixE⟩
  | .X₆ => ⟨_, check_extTreeSixX⟩
  | .E₇ => ⟨_, check_extTreeSevenE⟩
  | .affineE₆ => ⟨_, check_extTreeSevenAffine⟩
  | .X₇ => ⟨_, check_extTreeSevenX⟩
  | .E₈ => ⟨_, check_extTreeEightE⟩
  | .affineE₇ => ⟨_, check_extTreeEightAffine⟩
  | .ellipticE₆ => ⟨_, check_extTreeEightElliptic⟩
  | .affineE₈ => ⟨_, check_extTreeNineAffine⟩
  | .ellipticE₇ => ⟨_, check_extTreeNineElliptic⟩
  | .ellipticE₈ => ⟨_, check_extTreeTenElliptic⟩

variable {V : Type*} [DecidableEq V] [Fintype V] {A : Matrix V V ℤ}

/-- If the class of a connected matrix of bounded class contains the representative of a type on
a proper subset of the indices, it contains that of a larger type. -/
theorem exists_contains_nextTypes (hs : Skew A) (hc : IsConnectedQuiver A) (hb : BoundedTwo A)
    {t : ExceptionalType} (h : Contains A (rep t)) (hlt : t.rank < Fintype.card V) :
    ∃ t' ∈ nextTypes t, Contains A (rep t') := by
  obtain ⟨B, f, hB, hf⟩ := h
  have hne : ∃ v, v ∉ Set.range f := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective f fun v => hcon v
    simp at this
    omega
  obtain ⟨v₀, hv₀⟩ := hne
  have hpos : 0 < t.rank := by cases t <;> decide
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x, x ∈ Set.range f ∧ ∃ y, y ∉ Set.range f ∧
      (SimpleGraph.fromRel fun i j => B i j ≠ 0).Adj x y := by
    obtain ⟨p⟩ := (hc.of_reach hB).preconnected (f ⟨0, hpos⟩) v₀
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (Set.range f) ⟨_, rfl⟩ hv₀
    exact ⟨_, hd1, _, hd2, d.adj⟩
  obtain ⟨i, rfl⟩ := hx
  have hne' : B y (f i) ≠ 0 := by
    rcases (SimpleGraph.fromRel_adj _ _ _).1 hxy with ⟨-, h | h⟩
    · rw [(hs.of_reach hB) (f i) y]
      simpa using h
    · exact h
  obtain ⟨T, hT⟩ := exists_check_nextTypes t
  obtain ⟨t', ht', h'⟩ := T.exists_contains (hs.of_reach hB) (hb.of_reach hB) hf
    (fun j hj => hy ⟨j, hj⟩) ⟨i, hne'⟩ (nextTypes t) [] (by simp) (by simp) hT
  exact ⟨t', ht', h'.of_reach hB⟩

/-- A connected skew-symmetric matrix of bounded class whose class contains the representative of
an exceptional type is mutation equivalent to a standard quiver of an exceptional type. -/
theorem exists_isExceptionalQuiver_of_contains (hs : Skew A) (hc : IsConnectedQuiver A) (hb : BoundedTwo A)
    (t : ExceptionalType) (h : Contains A (rep t)) :
    ∃ (t' : ExceptionalType) (A' : Matrix V V ℤ),
      IsExceptionalQuiver t' A' ∧ SameExchangeType A A' := by
  induction hd : Fintype.card V - t.rank generalizing t with
  | zero =>
    obtain ⟨B, f, hB, hf⟩ := h
    have hle := Fintype.card_le_of_embedding f
    rw [Fintype.card_fin] at hle
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, by simp; omega⟩
    refine ⟨t, B, ?_, Equiv.refl V, ?_⟩
    · have : Matrix.reindex (Equiv.ofBijective f hbij) (Equiv.ofBijective f hbij) (rep t) = B := by
        ext a b
        obtain ⟨i, rfl⟩ := (Equiv.ofBijective f hbij).surjective a
        obtain ⟨j, rfl⟩ := (Equiv.ofBijective f hbij).surjective b
        simp [← hf]
      exact this ▸ isExceptionalQuiver_reindex_rep t _
    · simpa [Reach] using hB
  | succ d ih =>
    obtain ⟨t', ht', h'⟩ := exists_contains_nextTypes hs hc hb h (by omega)
    have := rank_of_mem_nextTypes ht'
    exact ih t' h' (by omega)

end Cluster.Quiv
