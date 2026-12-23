/-
Chains of moves and free stabilisations of numbered diagrams through admissible ones.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.AdmissibleMoves
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.MoveClass
import Canon.Lemmas.FloerAnalysis.LINK.StepChain

/-!
# Chains through admissible diagrams

A move need not keep admissibility.  But from an admissible balanced diagram with distinct further
points every chain of moves and free stabilisations can be replaced by one through admissible
diagrams, ending at an admissible diagram isotopic to the end of the given one; if that is
admissible, at itself (after Ozsváth and Szabó, Section 5, where diagrams are made admissible by
isotopies of the curves).

## Main results

* `FloerAnalysis.Link.LeadsTo.exists_admissibleSteps`: the chain to an admissible isotopic diagram.
* `FloerAnalysis.Link.LeadsTo.admissibleSteps`: the chain to an admissible end.
* `FloerAnalysis.Link.LinkPointed.IsMove.of_renumber`: a move after a renumbering, before it.
-/

open Set Function Manifold3 Relation
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open LinkPointed (IsBalanced)

variable {r : ℕ}

/-- A move with an admissible end is a step through admissible diagrams. -/
theorem IsAdmissibleStep.move {k : ℕ} {P Q : LinkPointed k} {comp : Fin k → Fin r}
    (h : P.IsMove Q) (hQ : Q.D.IsAdmissible) :
    IsAdmissibleStep (r := r) ⟨k, P, comp⟩ ⟨k, Q, comp⟩ :=
  ⟨.move h, hQ⟩

/-- **Chains lift.**  From an admissible balanced diagram with distinct further points a chain of
moves and free stabilisations gives one through admissible diagrams to an admissible diagram
isotopic to its end, which is again balanced with distinct further points. -/
theorem LeadsTo.exists_admissibleSteps {x y : OnComponents r} (h : LeadsTo x y)
    (hb : x.2.1.IsBalanced x.2.2) (hinj : Injective x.2.1.z) (hadm : x.2.1.D.IsAdmissible) :
    y.2.1.IsBalanced y.2.2 ∧ Injective y.2.1.z ∧ ∃ R : LinkPointed y.1, R.D.IsAdmissible ∧
      y.2.1.IsIsotopic R ∧ ReflTransGen IsAdmissibleStep x ⟨y.1, R, y.2.2⟩ := by
  induction h with
  | refl => exact ⟨hb, hinj, x.2.1, hadm, .refl hb.z_notMem, .refl⟩
  | @tail y z _ hstep ih =>
    obtain ⟨hy, hyz, R₀, hR₀, hiso₀, hchain⟩ := ih
    cases hstep with
    | @move k P Q comp hmove =>
      have hQ : Q.IsBalanced comp := hy.of_isMove hmove
      refine ⟨hQ, LinkPointed.injective_z_of_isMove hyz hmove, ?_⟩
      rcases hmove with hd | hi | hs | hs | hs
      · obtain ⟨R', hR', hQR', hd'⟩ := hd.exists_isAdmissible hiso₀ hR₀
        exact ⟨R', hR', hQR', hchain.tail (.move (.inl hd') hR')⟩
      · exact ⟨R₀, hR₀, hi.symm.trans hiso₀, hchain⟩
      · obtain ⟨R, R', hR, hR', hPR, hQR', hs'⟩ :=
          hs.exists_isAdmissible hy.z_notMem hQ.z_notMem
        exact ⟨R', hR', hQR', (hchain.tail (.move (.inr (.inl (hiso₀.symm.trans hPR))) hR)).tail
          (.move (.inr (.inr (.inl hs'))) hR')⟩
      · obtain ⟨R, R₁, R', hR, hR₁, hR', hPR, hQR', hs', hd⟩ :=
          hs.exists_isAdmissible hy.z_notMem
        exact ⟨R', hR', hQR', ((hchain.tail (.move (.inr (.inl (hiso₀.symm.trans hPR))) hR)).tail
          (.move (.inr (.inr (.inr (.inl hs')))) hR₁)).tail (.move (.inl hd) hR')⟩
      · obtain ⟨R, R₁, R', hR, hR₁, hR', hQR, hPR', hs', hd⟩ :=
          hs.exists_isAdmissible hQ.z_notMem
        exact ⟨R, hR, hQR, ((hchain.tail (.move (.inr (.inl (hiso₀.symm.trans hPR'))) hR')).tail
          (.move (.inl hd.symm) hR₁)).tail (.move (.inr (.inr (.inr (.inr hs')))) hR)⟩
    | @free k P i Q comp hfree =>
      refine ⟨hy.of_isFreeStep (fun _ hj => hyz.ne hj) hfree, hfree.injective_z hyz, ?_⟩
      obtain ⟨R, R₁, R', hR, hR₁, hR', hPR, hQR', hs', hd⟩ :=
        hfree.exists_isAdmissible hy.z_notMem hyz
      exact ⟨R', hR', hQR', ((hchain.tail (.move (.inr (.inl (hiso₀.symm.trans hPR))) hR)).tail
        (show IsAdmissibleStep ⟨k, R, comp⟩ ⟨k + 1, R₁, Fin.snoc comp (comp i)⟩ from
          ⟨.free hs', hR₁⟩)).tail (.move (.inl hd) hR')⟩

/-- A chain with admissible ends from a balanced diagram with distinct further points gives one
through admissible diagrams between the same ends. -/
theorem LeadsTo.admissibleSteps {x y : OnComponents r} (h : LeadsTo x y)
    (hb : x.2.1.IsBalanced x.2.2) (hinj : Injective x.2.1.z) (hadm : x.2.1.D.IsAdmissible)
    (hy : y.2.1.D.IsAdmissible) : ReflTransGen IsAdmissibleStep x y := by
  obtain ⟨-, -, R, -, hiso, hchain⟩ := h.exists_admissibleSteps hb hinj hadm
  exact hchain.tail (.move (.inr (.inl hiso.symm)) hy)

namespace LinkPointed

/-- Renumbering back and forth gives the diagram. -/
theorem renumber_symm_renumber {k : ℕ} (P : LinkPointed k) (σ : Equiv.Perm (Fin k)) :
    (P.renumber σ.symm).renumber σ = P := by
  obtain ⟨D, w, z, hw, hr⟩ := P
  simp [renumber, Function.comp_assoc]

/-- A move from a renumbered diagram is one, before renumbering, to the end renumbered back. -/
theorem IsMove.of_renumber {k : ℕ} {P Q : LinkPointed k} {σ : Equiv.Perm (Fin k)}
    (h : (P.renumber σ).IsMove Q) : P.IsMove (Q.renumber σ.symm) := by
  have key : ∀ {f : P.D.Surface → Q.D.Surface}, (P.renumber σ).Matches Q f →
      P.Matches (Q.renumber σ.symm) f := fun {f} hm i => by
    have := hm (σ i)
    simpa using this
  have key' : ∀ {f : Q.D.Surface → P.D.Surface}, Q.Matches (P.renumber σ) f →
      (Q.renumber σ.symm).Matches P f := fun {f} hm i => by
    have := hm (σ i)
    simpa using this
  have hz : range (Q.renumber σ.symm).z = range Q.z := σ.surjective.range_comp Q.z
  have hz' : range (P.renumber σ).z = range P.z := σ.symm.surjective.range_comp P.z
  rcases h with ⟨e, he, hm⟩ | ⟨e, hm, hl, hu⟩ | ⟨e, hm, hs⟩ | h | h
  · exact .inl ⟨e, he, key hm⟩
  · exact .inr (.inl ⟨e, key hm, by rwa [hz], by rwa [hz]⟩)
  · exact .inr (.inr (.inl ⟨e, key hm, by rwa [hz]⟩))
  · obtain ⟨p, a, b, c, f, hp, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩ := h
    exact .inr (.inr (.inr (.inl ⟨p, a, b, c, f, by rwa [hz'] at hp, h2, h3, h4, h5, h6, h7, h8,
      h9, key hm⟩)))
  · obtain ⟨p, a, b, c, f, hp, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩ := h
    exact .inr (.inr (.inr (.inr ⟨p, a, b, c, f, by rwa [hz], h2, h3, h4, h5, h6, h7, h8,
      h9, key' hm⟩)))

end LinkPointed

end FloerAnalysis.Link

end
