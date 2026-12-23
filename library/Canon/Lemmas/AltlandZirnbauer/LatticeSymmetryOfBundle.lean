import Canon.AltlandZirnbauer.BandInsulator
import Canon.Lemmas.AltlandZirnbauer.SplittingConjugation

/-!
# Symmetry data that act on a bundle of Bloch states

The symmetry data of a band insulator are a group of finite index over its translations, two signs,
a twisted extension and a splitting of it over the translations.  A lattice symmetry in the sense of
`AltlandZirnbauer.LatticeSymmetry` asks in addition that conjugation respects the splitting.  If the
extension acts on any non-zero bundle of Bloch states, this holds by itself.

## Main results

* `AltlandZirnbauer.exists_latticeSymmetry_of_mulAction`
-/

namespace AltlandZirnbauer

/-- **Symmetry data that act on Bloch states are a lattice symmetry.**  Let `G` be a group with two
signs `φ` and `c`, both trivial on a normal subgroup `N ≅ ℤ^d` of finite index, and let `τ` be a
`φ`-twisted extension of `G` with a splitting `s` over `N`.  Let the extension act on a set `X` over
the Brillouin torus, as on the non-zero vectors of a bundle: along the action of `G` on momenta, the
translations acting over the momentum `χ` as the phases `χ(n)`, and the circle freely at some point.
Then these data, with no further condition, make up a lattice symmetry. -/
theorem exists_latticeSymmetry_of_mulAction {d : ℕ} {G : Type} [Group G] {φ c : G →* ℤˣ}
    {N : Subgroup G} [hN : N.Normal] [hi : N.FiniteIndex] (b : Multiplicative (Fin d → ℤ) ≃* N)
    (hφ : ∀ n ∈ N, φ n = 1) (hc : ∀ n ∈ N, c n = 1) (τ : TwistedExtension φ) (s : N →* τ.carrier)
    (hs : ∀ n, τ.ext.rightHom (s n) = n) {X : Type*} [MulAction τ.carrier X]
    (p : X → BrillouinTorus N)
    (hp : ∀ (e : τ.carrier) (x : X) (n : N),
      p (e • x) ⟨τ.ext.rightHom e * n * (τ.ext.rightHom e)⁻¹, hN.conj_mem n n.2 _⟩ =
        signAct (φ (τ.ext.rightHom e)) (p x n))
    (hsp : ∀ n x, s n • x = τ.ext.inl (p x n) • x) {x₀ : X}
    (hx₀ : ∀ z, τ.ext.inl z • x₀ = x₀ → z = 1) :
    ∃ (σ : LatticeSymmetry d) (i : σ.sym ≃* G) (j : σ.extension.carrier ≃* τ.carrier)
      (k : σ.translations ≃* N), σ.antiunitary = φ.comp i ∧ σ.hamiltonian = c.comp i ∧
        (∀ n, (k n : G) = i n) ∧ (∀ v, k (σ.basis v) = b v) ∧
        (∀ z, j (σ.extension.ext.inl z) = τ.ext.inl z) ∧
        (∀ x, i (σ.extension.ext.rightHom x) = τ.ext.rightHom (j x)) ∧
        ∀ n, j (σ.splitting n) = s (k n) :=
  ⟨{  sym := G, antiunitary := φ, hamiltonian := c, translations := N, normal := hN
      finiteIndex := hi, basis := b, antiunitary_translation := hφ, hamiltonian_translation := hc
      extension := τ, splitting := s, rightHom_splitting := hs
      conj_splitting := τ.conj_section_of_mulAction s hs (fun x n => p x n) hp hsp hx₀ },
    .refl _, .refl _, .refl _, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

end AltlandZirnbauer
