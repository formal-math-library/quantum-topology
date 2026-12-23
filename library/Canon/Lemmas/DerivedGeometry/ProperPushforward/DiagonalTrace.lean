import Canon.Lemmas.DerivedGeometry.ProperPushforward.DualRestriction
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalDuality

/-!
# The dualising object on the self-intersection of the diagonal

Let `π : K ⥤ X` be pullback from a point with right adjoint `Γ`, `q p : X ⥤ T` the pullbacks to a
product and `Δ : T ⥤ X` the restriction to the diagonal.  Suppose that base change and the
projection formula hold, that a trace which is bijective on exterior products is bijective
everywhere (`bijective_trace_of_generators`) and that `Δ' 1` has a dual.  Then an object `E` that
represents `a ↦ (Γ a ⟶ 1)` comes with one map `τ : Δ' 1 ⟶ q E` such that, after every monoidal
functor `F` out of `T`, the maps
`c ⊗ F Δ' 1 ⟶ F (q E)` are the maps `c ⟶ F Δ' 1`, the map `F τ` corresponding to the unit
(Verdier).

## Main results

* `ProperPushforward.exists_diagonal_trace`: the statement.
-/

noncomputable section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace ProperPushforward

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {T : Type u₂} [Category.{v₂} T] [MonoidalCategory T]
  {K : Type u₃} [Category.{v₃} K] [MonoidalCategory K]
  {q p : X ⥤ T} [q.Monoidal] [p.Monoidal] {q' p' : T ⥤ X} (adjq : q ⊣ q') (adjp : p ⊣ p')
  {π : K ⥤ X} [π.Monoidal] {Γ : X ⥤ K} (adjπ : π ⊣ Γ) (w : π ⋙ q ≅ π ⋙ p)
  [NatTrans.IsMonoidal w.hom] {E : X} (ε : Γ.obj E ⟶ 𝟙_ K)
  {Δ : T ⥤ X} [Δ.Monoidal] {Δ' : X ⥤ T} (adj : Δ ⊣ Δ')

/-- **The dualising object on the self-intersection of the diagonal.** -/
theorem exists_diagonal_trace
    (hexp : ∀ a, IsIso (adjπ.exchangeMap adjp w.inv a))
    (hexq : ∀ a, IsIso (adjπ.exchangeMap adjq w.hom a))
    (hpπ : ∀ a v, IsIso (adjπ.projectionMapRight a v))
    (hpq : ∀ a c, IsIso (adjq.projectionMap a c))
    (hpp : ∀ c a, IsIso (adjp.projectionMapRight c a))
    (hpΔ : ∀ c, IsIso (adj.projectionMap c (𝟙_ X)))
    (hε : ∀ c : X, Function.Bijective fun g : c ⟶ E => Γ.map g ≫ ε)
    (j : Δ' ⋙ p' ≅ 𝟭 X) (D' : T) [ExactPairing (Δ'.obj (𝟙_ X)) D']
    (hgen : ∀ (Y : T) (tr : p'.obj Y ⟶ 𝟙_ X), (∀ (a b b' : X) (V : K),
      Nonempty (ExactPairing b b') → Nonempty (ExactPairing V (Γ.obj b')) →
        Function.Bijective fun f : q.obj a ⊗ p.obj b ⟶ Y => p'.map f ≫ tr) →
      ∀ N, Function.Bijective fun f : N ⟶ Y => p'.map f ≫ tr) :
    ∃ τ : Δ'.obj (𝟙_ X) ⟶ q.obj E,
      ∀ {M : Type u₄} [Category.{v₄} M] [MonoidalCategory M] (F : T ⥤ M) [F.Monoidal],
      ∃ Φ : ∀ c : M, (c ⊗ F.obj (Δ'.obj (𝟙_ X)) ⟶ F.obj (q.obj E)) ≃
        (c ⟶ F.obj (Δ'.obj (𝟙_ X))),
      (∀ {c c' : M} (f : c' ⟶ c) (g : c ⊗ F.obj (Δ'.obj (𝟙_ X)) ⟶ F.obj (q.obj E)),
        Φ c' (f ▷ _ ≫ g) = f ≫ Φ c g) ∧
      Φ (𝟙_ M) ((λ_ _).hom ≫ F.map τ) =
        Functor.LaxMonoidal.ε F ≫ F.map (adj.homEquiv _ _ (η Δ)) := by
  have := hexp; have := hexq; have := hpπ; have := hpq; have := hpp; have := hpΔ
  have htr : ∀ N : T, Function.Bijective fun f : N ⟶ q.obj E =>
      p'.map f ≫ pushTrace adjp adjπ w ε :=
    hgen _ _ fun a b b' V ⟨_⟩ ⟨_⟩ =>
      bijective_pairing_box adjq adjp adjπ w ε (a := a) (b := b) b' V hε
  obtain ⟨τ, ψ, -, hψ⟩ := exists_iso_tensor_dual adj j (pushTrace adjp adjπ w ε) htr D'
  refine ⟨τ, fun {M} _ _ F _ => ?_⟩
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_natural_equiv_of_dual F τ (adj.homEquiv _ _ (η Δ)) ψ hψ
  exact ⟨Φ, hΦ, hΦ'⟩

end ProperPushforward

end
