/-
The signs of renumberings of the crossings of a composite diagram.
-/
import Canon.Lemmas.BarNatan.MovieRelabel
import Canon.Lemmas.BarNatan.OperationLaws

/-!
# The signs of renumberings of crossings

A renumbering of the crossings of a diagram enters the chain map of a relabelling with the sign
`BarNatan.cubeInvSign`.  The sign is `1` for a renumbering that keeps the order of the crossings.
For a renumbering of the crossings of a composite diagram, piece by piece, that keeps the order in
all pieces but the first it is the sign of the renumbering of the first piece.
-/

namespace BarNatan

/-- A renumbering that keeps the order of the crossings has the sign `1`. -/
theorem cubeInvSign_lift_eq_one {n n' : ℕ} (E : Fin n ≃ Fin n') (hE : StrictMono E)
    (a : Fin n → Bool) : cubeInvSign inferInstance (LinearOrder.lift' E E.injective) a = 1 :=
  cubeInvSign_eq_one inferInstance (LinearOrder.lift' E E.injective) (fun _ _ h => hE h) a

/-- **The sign of a renumbering piece by piece.**  If a renumbering of the crossings of a composite
diagram renumbers those of every piece, and keeps their order in all pieces but the first, its sign
is that of the renumbering of the first piece. -/
theorem cubeInvSign_lift_eq_head {d : ℕ} {n n' : Fin (d + 1) → ℕ} (e : ∀ i, Fin (n i) ≃ Fin (n' i))
    (he : ∀ j : Fin d, StrictMono (e j.succ)) (E : Fin (∑ i, n i) ≃ Fin (∑ i, n' i))
    (hE : ∀ i c, E (finSigmaFinEquiv ⟨i, c⟩) = finSigmaFinEquiv ⟨i, e i c⟩)
    (a : Fin (∑ i, n i) → Bool) :
    cubeInvSign inferInstance (LinearOrder.lift' E E.injective) a =
      cubeInvSign inferInstance (LinearOrder.lift' (e 0) (e 0).injective)
        fun c => a (finSigmaFinEquiv ⟨0, c⟩) := by
  have hf : Function.Injective fun c : Fin (n 0) =>
      (finSigmaFinEquiv (⟨0, c⟩ : Σ i, Fin (n i)) : Fin (∑ i, n i)) := fun c c' h =>
    eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2
  refine congrArg ((-1 : ℤ) ^ ·) (Eq.trans (congrArg Set.ncard ?_)
    (Set.ncard_image_of_injective _ (hf.prodMap hf)))
  ext ⟨x, y⟩
  constructor
  · obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨⟨i', c'⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    rintro ⟨h1, h2, h3 : finSigmaFinEquiv _ < finSigmaFinEquiv _, h4 : E _ < E _⟩
    rw [hE, hE] at h4
    have hi : i = i' := le_antisymm
      (not_lt.1 fun h => lt_asymm h3 (finSigmaFinEquiv_lt_of_fst_lt i' i c' c h))
      (not_lt.1 fun h => lt_asymm h4 (finSigmaFinEquiv_lt_of_fst_lt i i' (e i c) (e i' c') h))
    subst hi
    have h5 : c < c' := not_le.1 fun h => (h.lt_or_eq).elim
      (fun h => lt_asymm h3 (finSigmaFinEquiv_lt_of_snd_lt i c' c h))
      fun h => lt_irrefl _ (h ▸ h3)
    have h6 : e i c' < e i c := not_le.1 fun h => (h.lt_or_eq).elim
      (fun h => lt_asymm h4 (finSigmaFinEquiv_lt_of_snd_lt i (e i c) (e i c') h))
      fun h => lt_irrefl _ (h ▸ h4)
    revert c c'
    refine Fin.cases (fun c c' h1 h2 _ _ h5 h6 => ⟨(c, c'), ⟨h1, h2, h5, h6⟩, rfl⟩)
      (fun j c c' _ _ _ _ h5 h6 => absurd (he j h5) (lt_asymm h6)) i
  · rintro ⟨⟨c, c'⟩, ⟨h1, h2, h3, h4⟩, h⟩
    cases h
    refine ⟨h1, h2, finSigmaFinEquiv_lt_of_snd_lt 0 c c' h3, ?_⟩
    change E _ < E _
    rw [hE, hE]
    exact finSigmaFinEquiv_lt_of_snd_lt 0 _ _ h4

end BarNatan
