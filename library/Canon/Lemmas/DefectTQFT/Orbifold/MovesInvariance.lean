/-
Chains of oriented moves give chains of duals of moves.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Exchange
import Canon.Lemmas.DefectTQFT.Orbifold.NormalForm

/-!
# Decorated duals along chains of oriented moves

An oriented filling of a boundary is carried by a chain of oriented moves through fillings of the
same boundary, with orientations of one boundary. So if the decorated duals of these fillings are
bordisms between two objects with given names of the ends in the boundary, then duals of moves join
those at the two ends of the chain.

* `DefectTQFT.OrbifoldDatum.moves_of_orientedMoves`: the duals of the moves.
-/

noncomputable section

open Finset Pachner CategoryTheory

namespace DefectTQFT

universe u w

variable {n : ℕ} {D : DefectData.{u} n}

/-- Signs that give one orientation have one dual. -/
theorem OrbifoldLabels.natDual_eq_of_natSign_eq (A : OrbifoldLabels D) {K : Set (Finset ℕ)}
    (hK : IsFiniteComplex K) {ω : (Fin (n + 1) → ℕ) → ℤ} {σ σ' : Finset ℕ → ℤˣ}
    (hσ : ∀ g, Function.Injective g → univ.image g ∈ K → (natSign σ (List.ofFn g) : ℤ) = ω g)
    (hσ' : ∀ g, Function.Injective g → univ.image g ∈ K → (natSign σ' (List.ofFn g) : ℤ) = ω g) :
    A.natDual 0 K hK (natSign σ) = A.natDual 0 K hK (natSign σ') := by
  refine A.natDual_congr hK fun l hnd hl hlen => ?_
  obtain ⟨g, rfl⟩ : ∃ g : Fin (n + 1) → ℕ, List.ofFn g = l :=
    ⟨fun i => l[i.1]'(by omega),
      List.ext_getElem (by rw [List.length_ofFn]; omega) fun i h₁ h₂ => List.getElem_ofFn h₁⟩
  rw [toFinset_ofFn] at hl
  exact Units.ext ((hσ g (List.nodup_ofFn.1 hnd) hl).trans
    (hσ' g (List.nodup_ofFn.1 hnd) hl).symm)

namespace OrbifoldDatum

variable {k : Type w} [Field k] {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]
  {B K L : Set (Finset ℕ)} {ω ω' : (Fin (n + 1) → ℕ) → ℤ} {σ σ' : Finset ℕ → ℤˣ}

/-- **Chains of oriented moves give chains of duals of moves.** If the decorated dual of every
filling of `B` with an orientation of the boundary of the given one is a bordism with the given
ends, duals of moves join the decorated duals at the two ends of a chain of oriented moves. -/
theorem moves_of_orientedMoves (O : OrbifoldDatum Z) {M N : DefectObj D} {i o : ℕ → ℕ}
    (hK : IsFilling n B K) (hω : IsOrientation n B K ω)
    (hin : ∀ v ∈ M.complex.vertices, Finset.equivBitIndices (i v) ∈ B)
    (hout : ∀ v ∈ N.complex.vertices, Finset.equivBitIndices (o v) ∈ B)
    (hvalid : ∀ (P : Set (Finset ℕ)) (α : (Fin (n + 1) → ℕ) → ℤ) (τ : Finset ℕ → ℤˣ)
      (hP : IsFilling n B P), IsOrientation n B P α →
      (∀ f : Fin n → ℕ, ∑ᶠ x, α (Fin.cons x f) = ∑ᶠ x, ω (Fin.cons x f)) →
      (∀ g, Function.Injective g → univ.image g ∈ P → (natSign τ (List.ofFn g) : ℤ) = α g) →
      ∃ W : DefectBordism M N, W.inMap = i ∧ W.outMap = o ∧
        W.complex = O.toOrbifoldLabels.natDual 0 P hP.isFiniteComplex (natSign τ))
    (h : Relation.ReflTransGen (OrientedMove B n) (K, ω) (L, ω'))
    (hσ : ∀ g, Function.Injective g → univ.image g ∈ K → (natSign σ (List.ofFn g) : ℤ) = ω g)
    (hσ' : ∀ g, Function.Injective g → univ.image g ∈ L → (natSign σ' (List.ofFn g) : ℤ) = ω' g)
    (hL : IsFiniteComplex L) (W W' : DefectBordism M N)
    (hW : W.complex = O.toOrbifoldLabels.natDual 0 K hK.isFiniteComplex (natSign σ))
    (hW' : W'.complex = O.toOrbifoldLabels.natDual 0 L hL (natSign σ'))
    (hWi : Set.EqOn W.inMap i M.complex.vertices) (hWo : Set.EqOn W.outMap o N.complex.vertices)
    (hW'i : Set.EqOn W'.inMap i M.complex.vertices)
    (hW'o : Set.EqOn W'.outMap o N.complex.vertices) :
    Relation.ReflTransGen O.toOrbifoldLabels.Move W.toHom W'.toHom := by
  suffices ∀ Y, Relation.ReflTransGen (OrientedMove B n) (K, ω) Y →
      IsFilling n B Y.1 ∧ IsOrientation n B Y.1 Y.2 ∧
        (∀ f : Fin n → ℕ, ∑ᶠ x, Y.2 (Fin.cons x f) = ∑ᶠ x, ω (Fin.cons x f)) ∧
        ∀ (τ : Finset ℕ → ℤˣ) (hY : IsFiniteComplex Y.1) (V : DefectBordism M N),
          (∀ g, Function.Injective g → univ.image g ∈ Y.1 →
            (natSign τ (List.ofFn g) : ℤ) = Y.2 g) →
          V.complex = O.toOrbifoldLabels.natDual 0 Y.1 hY (natSign τ) →
          Set.EqOn V.inMap i M.complex.vertices → Set.EqOn V.outMap o N.complex.vertices →
            Relation.ReflTransGen O.toOrbifoldLabels.Move W.toHom V.toHom from
    (this _ h).2.2.2 σ' hL W' hσ' hW' hW'i hW'o
  intro Y hY
  induction hY with
  | refl =>
    refine ⟨hK, hω, fun _ => rfl, fun τ _ V hτ hV hVi hVo => ?_⟩
    rw [DefectBordism.toHom_eq_of_complex_eq (W := W) ?_ (hVi.trans hWi.symm) (hVo.trans hWo.symm)]
    rw [hW, hV]
    exact O.toOrbifoldLabels.natDual_eq_of_natSign_eq hK.isFiniteComplex hτ hσ
  | @tail S T _ hstep ih =>
    obtain ⟨hS, hSω, hSb, hSZ⟩ := ih
    have hmove := hstep.boundedMove
    obtain ⟨-, hTω, hbd, hSfin, -, -, -, -, A, Q, hAQ, hadm, hA, -, he, hag⟩ := hstep
    have hB := hS.isFiniteComplex_bound
    obtain ⟨T₁, T₂⟩ := T
    obtain rfl : T₁ = exchange S.1 A Q := he
    refine ⟨hS.of_boundedMove hmove, hTω, fun f => (hbd f).trans (hSb f),
      fun τ _ V hτ hV hVi hVo => ?_⟩
    obtain ⟨τ₀, hτ₀⟩ := exists_natSign_eq hSω.alternating hSω.natAbs_eq
    obtain ⟨U, hUi, hUo, hU⟩ := hvalid S.1 S.2 τ₀ hS hSω hSb hτ₀
    refine (hSZ τ₀ hS.isFiniteComplex U hτ₀ hU (hUi ▸ Set.eqOn_refl _ _)
      (hUo ▸ Set.eqOn_refl _ _)).tail ?_
    exact O.move_of_exchange hS.isFiniteComplex hB hS.bound_subset hAQ hadm
      hA hSω hTω hag hbd hτ₀ hτ U V hU hV (hUi.symm ▸ hVi) (hUo.symm ▸ hVo)
      (fun v hv => hUi.symm ▸ hin v hv) fun v hv => hUo.symm ▸ hout v hv

end OrbifoldDatum

end DefectTQFT

end
