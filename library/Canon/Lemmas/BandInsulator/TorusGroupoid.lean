/-
The twisting of the Brillouin torus on the groupoid of the point group.
-/
import Canon.Lemmas.KTheory.QuotientGroupoid

/-!
# The Brillouin torus as a groupoid with a line for each arrow

Freed and Moore let the point group of a crystal, its symmetries modulo the translations, act on the
Brillouin torus and read a twisting of this groupoid off the extended symmetry group.  The twisting
of the library is this one.

## Main result

* `AltlandZirnbauer.LatticeSymmetry.exists_groupoidTwist`: **the lines of the arrows.**
-/

open Bundle KTheory

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ}

/-- **The twisting `AltlandZirnbauer.LatticeSymmetry.twist` lives on the groupoid of the point
group**, the symmetries modulo the translations, acting on the Brillouin torus.  It is the twisting
`T` of this groupoid, in the sense of Freed and Moore, with the signs of the symmetry and with these
lines: an element `e` of the extended group is a continuous family `u e` of elements of length one
of the lines of its arrows, these multiply as in the group, and over the character `χ` a translation
`n` is the phase `χ n`.  The twisted bundles with two gradations and the K-groups agree. -/
theorem exists_groupoidTwist (σ : LatticeSymmetry d) :
    ∃ (T : GroupoidTwist (σ.twist.sym ⧸ σ.twist.kernel) σ.twist.space)
      (u : ∀ (e : σ.extension.carrier) (χ : σ.Torus),
        (T.line (QuotientGroup.mk (σ.extension.ext.rightHom e))).E χ)
      (Φ : KaroubiK σ.twist ≃+ T.K),
      (∀ g : σ.twist.sym, T.antilinearSign g = σ.antiunitary g ∧ T.paritySign g = σ.hamiltonian g) ∧
      (∀ e, Continuous fun χ => (⟨χ, u e χ⟩ : TotalSpace ℂ (T.line _).E)) ∧
      (∀ e χ, T.norm _ ⟨χ, u e χ⟩ = 1) ∧
      (∀ e e' h {χ ψ : σ.twist.space} (hψ : ψ = σ.momentumAct (σ.extension.ext.rightHom e') χ),
        T.mul h hψ (u e ψ) (u e' χ) = u (e * e') χ) ∧
      (∀ (n : σ.translations) p h {χ ψ : σ.twist.space} (hψ : ψ = p • χ) (a : (T.line p).E χ),
        T.mul h hψ (u (σ.splitting n) ψ) a = (BrillouinTorus.eval n ψ : ℂ) • a) ∧
      (∀ P, ∃ Q, IsQuotientTriple T u P Q) ∧ (∀ Q, ∃ P, IsQuotientTriple T u P Q) ∧
      ∀ P Q, IsQuotientTriple T u P Q → Φ (.mk P) = .mk Q := by
  obtain ⟨T, u, Φ, h₁, h₂, h₃, h₄, h₅, h⟩ := exists_karoubiK_addEquiv_groupoidTwist σ.twist
  refine ⟨T, u, Φ, h₁, h₂, h₃, h₄, fun n p h χ ψ hψ a => ?_, h⟩
  have h₆ := h₅ n 1 p
  rw [map_one, mul_one] at h₆
  exact (h₆ h hψ a).trans (by rw [Circle.coe_one, mul_one]; rfl)

end AltlandZirnbauer.LatticeSymmetry
