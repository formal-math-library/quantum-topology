import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.Gamma

/-!
# The values at `⟨1⟩` of the `Γ`-objects of bordisms

A tuple with one entry is its entry, so the values at `⟨1⟩` of the `Γ`-objects of bordisms and of
framed bordisms are the spaces of bordisms and of framed bordisms.

## Main results

* `HigherBord.nonempty_pBordGamma_one_iso`
* `HigherBord.nonempty_pBordFrGamma_one_iso`
-/

open CategoryTheory Opposite

namespace HigherBord

/-- The value at `⟨1⟩` of the `Γ`-object of bordisms is the space of bordisms. -/
theorem nonempty_pBordGamma_one_iso (n d : ℕ) :
    Nonempty ((PBordGamma n d).obj (1 : ℕ) ≅ PBord n d) :=
  ⟨NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun p ↦ ⟨(p.1.1, p.1.2 0), by
            obtain ⟨⟨r, h⟩, -⟩ := p.2
            obtain ⟨σ, hI, hM⟩ := h 0
            exact ⟨r, σ, hI, hM⟩⟩
          invFun := fun q ↦ ⟨(q.1.1, fun _ ↦ q.1.2), by
            obtain ⟨r, σ, hI, hM⟩ := q.2
            exact ⟨⟨r, fun _ ↦ ⟨σ, hI, hM⟩⟩, fun β β' h ↦ absurd (Subsingleton.elim β β') h⟩⟩
          left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (funext fun β ↦ by
            rw [Subsingleton.elim β 0]))
          right_inv := fun _ ↦ rfl })
      (fun f ↦ by
        ext p : 3
        rfl))
    (fun g ↦ by
      ext L p : 4
      rfl)⟩

/-- The value at `⟨1⟩` of the `Γ`-object of framed bordisms is the space of framed bordisms. -/
theorem nonempty_pBordFrGamma_one_iso (n d : ℕ) :
    Nonempty ((PBordFrGamma n d).obj (1 : ℕ) ≅ PBordFr n d) :=
  ⟨NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun p ↦ ⟨(p.1.1, p.1.2 0), by
            obtain ⟨⟨r, h⟩, -⟩ := p.2
            obtain ⟨σ, hI, hG⟩ := h 0
            exact ⟨r, σ, hI, hG⟩⟩
          invFun := fun q ↦ ⟨(q.1.1, fun _ ↦ q.1.2), by
            obtain ⟨r, σ, hI, hG⟩ := q.2
            exact ⟨⟨r, fun _ ↦ ⟨σ, hI, hG⟩⟩, fun β β' h ↦ absurd (Subsingleton.elim β β') h⟩⟩
          left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (funext fun β ↦ by
            rw [Subsingleton.elim β 0]))
          right_inv := fun _ ↦ rfl })
      (fun f ↦ by
        ext p : 3
        rfl))
    (fun g ↦ by
      ext L p : 4
      rfl)⟩

end HigherBord
