import Canon.Lemmas.Braid.Stabilisation

/-!
# From Markov equivalence of braids to a relation on braid words

An equivalence relation on braid words, given with their numbers of strands, that relates two
words of one braid, the two products of two words in either order, and a word with its
stabilisation, relates any two words whose braids are Markov equivalent
(`Braid.rel_of_markovEquiv`).
-/

namespace Braid

namespace BraidGroup

/-- The braid of a word, read on one more strand, is the braid of the word with the same
letters. -/
theorem inclSucc_mk (n : ℕ) (W : FreeGroup (Fin (n - 1))) :
    inclSucc n (mk n W) = mk (n + 1)
      (FreeGroup.map (fun i : Fin (n - 1) => (⟨i.val, by omega⟩ : Fin (n + 1 - 1))) W) := by
  have h : (inclSucc n).comp (mk n) = (mk (n + 1)).comp
      (FreeGroup.map (fun i : Fin (n - 1) => (⟨i.val, by omega⟩ : Fin (n + 1 - 1)))) := by
    ext i
    simp only [MonoidHom.comp_apply, mk_of, FreeGroup.map.of, inclSucc_σ]
  exact DFunLike.congr_fun h W

/-- The braid of a list of letters, read on one more strand, is the braid of the list with the
same letters. -/
theorem inclSucc_mk_mk (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    inclSucc n (mk n (FreeGroup.mk w)) = mk (n + 1)
      (FreeGroup.mk (w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))) := by
  rw [inclSucc_mk, FreeGroup.map.mk]

end BraidGroup

/-- An equivalence relation on braid words that relates any two words of one braid, the products
`w₁ w₂` and `w₂ w₁` of two words, and, on at least one strand, a word with the word on one more
strand that puts the last generator or its inverse in front of it, relates any two words whose
braids are Markov equivalent. A word on `n` strands is the list of its letters, the flag `true`
marking a generator and `false` the inverse of one. -/
theorem rel_of_markovEquiv
    (R : (Σ n, List (Fin (n - 1) × Bool)) → (Σ n, List (Fin (n - 1) × Bool)) → Prop)
    (hR : Equivalence R)
    (h_mk : ∀ (n : ℕ) (w w' : List (Fin (n - 1) × Bool)),
      BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') → R ⟨n, w⟩ ⟨n, w'⟩)
    (h_comm : ∀ (n : ℕ) (w₁ w₂ : List (Fin (n - 1) × Bool)), R ⟨n, w₁ ++ w₂⟩ ⟨n, w₂ ++ w₁⟩)
    (h_stab : ∀ (n : ℕ) (_ : 0 < n) (w : List (Fin (n - 1) × Bool)) (e : Bool),
      R ⟨n + 1, ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)⟩ ⟨n, w⟩)
    {n n' : ℕ} (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (h : MarkovEquiv ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨n', BraidGroup.mk n' (FreeGroup.mk w')⟩) : R ⟨n, w⟩ ⟨n', w'⟩ := by
  -- every braid has a word
  have word : ∀ {m : ℕ} (β : BraidGroup m),
      ∃ u : List (Fin (m - 1) × Bool), BraidGroup.mk m (FreeGroup.mk u) = β := by
    intro m β
    obtain ⟨W, rfl⟩ := BraidGroup.mk_surjective m β
    obtain ⟨u, rfl⟩ := Quot.exists_rep W
    exact ⟨u, rfl⟩
  -- the relation on braids: any two words of the two braids are related
  have key : ∀ x y : Σ n, BraidGroup n, MarkovEquiv x y →
      ∀ (v : List (Fin (x.1 - 1) × Bool)) (v' : List (Fin (y.1 - 1) × Bool)),
        BraidGroup.mk x.1 (FreeGroup.mk v) = x.2 → BraidGroup.mk y.1 (FreeGroup.mk v') = y.2 →
          R ⟨x.1, v⟩ ⟨y.1, v'⟩ := by
    -- a stabilisation
    have stab : ∀ x y : Σ n, BraidGroup n, IsStabilisation x y →
        ∀ (v : List (Fin (x.1 - 1) × Bool)) (v' : List (Fin (y.1 - 1) × Bool)),
          BraidGroup.mk x.1 (FreeGroup.mk v) = x.2 → BraidGroup.mk y.1 (FreeGroup.mk v') = y.2 →
            R ⟨x.1, v⟩ ⟨y.1, v'⟩ := by
      rintro ⟨m, β⟩ y ⟨i, hi, hy⟩ v v' hv hv'
      have hm : 0 < m := i.pos
      have hi₂ : i.val + 1 = m := hi
      have hi' : (⟨m - 1, by omega⟩ : Fin (m + 1 - 1)) = i := Fin.ext (by simp only; omega)
      have a := fun e => h_stab m hm v e
      have b := fun e => h_comm (m + 1) [((⟨m - 1, by omega⟩ : Fin (m + 1 - 1)), e)]
        (v.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 - 1)), x.2))
      have c : ∀ e, BraidGroup.mk (m + 1) (FreeGroup.mk
          ((v.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 - 1)), x.2)) ++
            [((⟨m - 1, by omega⟩ : Fin (m + 1 - 1)), e)])) =
          BraidGroup.inclSucc m β * BraidGroup.mk (m + 1)
            (FreeGroup.mk [((⟨m - 1, by omega⟩ : Fin (m + 1 - 1)), e)]) := by
        intro e
        rw [← FreeGroup.mul_mk, map_mul, ← BraidGroup.inclSucc_mk_mk]
        exact congrArg (fun t => BraidGroup.inclSucc m t * _) hv
      rcases hy with rfl | rfl
      · refine hR.trans (hR.symm (a true)) (hR.trans (b true) (h_mk _ _ _ ?_))
        rw [c true, hv', hi']
        rfl
      · refine hR.trans (hR.symm (a false)) (hR.trans (b false) (h_mk _ _ _ ?_))
        rw [c false, hv', hi']
        rfl
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with ⟨α, rfl⟩ | hxy | hxy
      · obtain ⟨m, β⟩ := x
        intro v v' hv hv'
        obtain ⟨u, rfl⟩ := word α
        refine hR.trans (h_mk m v (u ++ (FreeGroup.invRev u ++ v)) ?_)
          (hR.trans (h_comm m u (FreeGroup.invRev u ++ v)) (h_mk m _ v' ?_))
        · rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel_left]
        · rw [hv', ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_mul,
            map_inv, hv]
      · exact stab x y hxy
      · intro v v' hv hv'
        exact hR.symm (stab y x hxy v' v hv' hv)
    | refl x =>
      intro v v' hv hv'
      exact h_mk _ _ _ (hv.trans hv'.symm)
    | symm x y _ ih =>
      intro v v' hv hv'
      exact hR.symm (ih v' v hv' hv)
    | trans x y z _ _ ih₁ ih₂ =>
      intro v v' hv hv'
      obtain ⟨u, hu⟩ := word y.2
      exact hR.trans (ih₁ v u hv hu) (ih₂ u v' hu hv')
  exact key _ _ h w w' rfl rfl

end Braid
