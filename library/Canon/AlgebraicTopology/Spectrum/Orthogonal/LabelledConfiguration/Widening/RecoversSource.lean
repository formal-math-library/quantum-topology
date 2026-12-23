import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration.Sanity

open scoped TensorProduct InnerProductSpace
noncomputable section
namespace LabelledConfigurationSanity

/-- Description of the induced map: at a non-basepoint `b`, `C(U, α)(E)_b` is the supremum of
the `Eₐ` over the non-basepoint `a` with `α a = b`, and these subspaces are independent, so the
sum is direct, matching `F_b = ⊕_{α(a)=b} Eₐ`. This holds for every map `α`, in particular for
the based maps of the source. It assumes neither finiteness of the based sets nor countable
dimension of `U`, and it agrees with the source where those hypotheses hold.
See more: Schwede, Global homotopy theory, Construction 6.3.1.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem map_space_eq_directSum {U A B : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {a₀ : A} {b₀ : B} (α : A → B) (E : OrthogonalConfiguration U A a₀) {b : B} (hb : b ≠ b₀) :
    (E.map (b₀ := b₀) α).space b = ⨆ a : {a // a ≠ a₀ ∧ α a = b}, E.space a ∧
      iSupIndep fun a : {a // a ≠ a₀ ∧ α a = b} => E.space a := by
  refine ⟨(map_space_of_ne α E hb).trans
    (iSup_subtype_congr_of_ne_bot_coend E.space _ _ fun a ha =>
      ⟨fun h => ⟨fun h₀ => ha (by rw [h₀]; exact E.space_basepoint), h⟩, fun h => h.2⟩), ?_⟩
  refine OrthogonalFamily.independent (orthogonalFamily_iff_pairwise.2 fun a a' h => ?_)
  exact E.pairwise_isOrtho fun h' => h (Subtype.ext h')

/-- Behaviour outside the source's setting: for a map `α` that need not be based (Construction
6.3.1 takes based maps only), `map α` equals `map` at the based map that agrees with `α` off `a₀`
and sends `a₀` to `b₀`, since the subspace at `a₀` is zero. Outside the source's setting this
gives a value where the source gives none; on based maps the two sides are the same map.
See more: Schwede, Global homotopy theory, Construction 6.3.1.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem map_eq_map_update_basepoint {U A B : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [DecidableEq A] {a₀ : A} {b₀ : B} (α : A → B)
    (E : OrthogonalConfiguration U A a₀) :
    E.map (b₀ := b₀) α = E.map (Function.update α a₀ b₀) :=
  map_congr_of_ne_bot α _ E fun a ha =>
    (Function.update_of_ne (fun h => ha (by rw [h]; exact E.space_basepoint)) b₀ α).symm

/-- Probe off the source's regime at a named term: the map `2₊ → 1₊` that sends every element, the
basepoint too, to the one label is not based; `map` still sends `coordLines` to the whole of `ℂ²`
at that label, the value `ℂ e₀ ⊕ ℂ e₁` that the based collapse gives.
See more: Schwede, Global homotopy theory, Construction 6.3.1.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem coordLines_map_const :
    (coordLines.map (b₀ := (none : Option Unit)) fun _ => some ()).space (some ()) = ⊤ := by
  have h : Function.update (fun _ : Option (Fin 2) => (some () : Option Unit)) none none =
      Option.map fun _ => () := by
    funext o
    cases o <;> simp
  rw [map_eq_map_update_basepoint, h]
  exact coordLines_map_collapse

/-- The normal-form carrier and the coend quotient: `LabelledConfiguration U K k₀` is
homeomorphic to the quotient `(⊔ₙ Kⁿ × C(U, n₊)) / ∼` by `CoendRel` with the quotient topology,
through the map `[k; E] ↦ mk' k₀ k E`. This holds for every `U`; the source asks `U` to have
finite or countably infinite dimension, and there this is the source's space, except that the
products `Kⁿ × C(U, n₊)` are ordinary products, not compactly generated ones. `CoendRel` is this
module's reading of the coend relation, whose description in the source is incomplete. Both
claims on p. 20:.
See more: Schwede, Symmetric spectra, p. 20, unnumbered, prose (preparations for Example 1.20)
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem exists_homeomorph_quot_coendRel {U K : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [TopologicalSpace K] (k₀ : K) :
    ∃ e : Quot (LabelledConfiguration.CoendRel (U := U) k₀) ≃ₜ LabelledConfiguration U K k₀,
      ∀ p, e (Quot.mk _ p) = LabelledConfiguration.mk' k₀ p.2.1 p.2.2 := by
  let g : (Σ n : ℕ, (Fin n → K) × OrthogonalConfiguration U (Option (Fin n)) none) →
      LabelledConfiguration U K k₀ := fun p => LabelledConfiguration.mk' k₀ p.2.1 p.2.2
  have hg : Continuous g := continuous_coinduced_rng
  let f : Quot (LabelledConfiguration.CoendRel (U := U) k₀) → LabelledConfiguration U K k₀ :=
    Quot.lift g fun p q h => mk'_eq_of_coendRel k₀ p q h
  have hinj : Function.Injective f := by
    rintro ⟨⟨n, k, E⟩⟩ ⟨⟨m, k', E'⟩⟩ h
    exact Quot.sound ((mk'_eq_mk'_iff k₀ k E k' E').1 h)
  have hsurj : Function.Surjective f := fun X => by
    obtain ⟨n, k, E, h⟩ := mk'_surjective k₀ X
    exact ⟨Quot.mk _ ⟨n, k, E⟩, h⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨⟨e, continuous_quot_lift _ hg, ?_⟩, fun p => rfl⟩
  refine continuous_coinduced_dom.2 ?_
  exact continuous_quot_mk.congr fun p => (e.symm_apply_apply (Quot.mk _ p)).symm

end LabelledConfigurationSanity
end
