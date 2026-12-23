/-
The relative torsion of a pair of chain complexes, computed from the sign-refined torsions.
-/
import Canon.Lemmas.Checks.Torsion.HomologySequence
import Canon.Lemmas.Torsion.Contraction
import Canon.Torsion.Acyclic
import Canon.Torsion.SignRefined
import Mathlib.Tactic.LinearCombination

/-!
# Relative torsions and sign-refined torsions

Let `0 → C' → C → C'' → 0` be a short exact sequence of finite-dimensional chain complexes of
length `m` over a field, with based homology. The relative torsion `τ(C' ⊂ C)` is, up to the sign
`(-1)^θ`, the torsion of the homology sequence of the pair, an acyclic complex whose chain spaces
are based. For compatible bases of the chain spaces, Turaev computes it from the sign-refined
torsions:

`τ(C' ⊂ C) = (-1)^ν τˇ(C) / (τˇ(C') τˇ(C''))`,

where `θ = ∑_i ((β_i(C) + 1) (β_i(C') + β_i(C'')) + β_{i-1}(C') β_i(C''))` and
`ν = ∑_i α_i(C'') α_{i-1}(C')`. This is `Checks.RelativeTorsion.relativeTorsion_eq`. It relates the
torsion of an acyclic complex `Torsion.acyclicTorsion` to the torsions with based homology, and it
fixes the sign in `Torsion.signRefinedTorsion`.

The auxiliary choices for the homology sequence give bases of the three homologies that are adapted
to the maps of the sequence. For these, auxiliary choices for `C'` and `C''` give auxiliary choices
for `C`, and the determinants multiply up to a sign (`exists_adapted_splittings`,
`exists_torsion_adapted`); the parity of the sum of the exponents is computed in `exponent_eq`.
-/

open CategoryTheory

universe u v

namespace Checks.RelativeTorsion

open Torsion Finset

variable {F : Type u} [Field F]

section Blocks

variable {V' V V'' : Type v} [AddCommGroup V'] [Module F V']
  [AddCommGroup V] [Module F V] [AddCommGroup V''] [Module F V'']

/-- **Determinants in a short exact sequence.** A sequence of vectors of `V` in six blocks, three of
which come from `V'`, has the product of the determinants of these blocks in `V'` and of the images
of the other blocks in `V''`, up to the sign of the permutation of the blocks. -/
theorem bracket_blocks (f : V' →ₗ[F] V) (g : V →ₗ[F] V'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g) {n' n'' n : ℕ}
    (c' : Module.Basis (Fin n') F V') (c'' : Module.Basis (Fin n'') F V'')
    (c : Module.Basis (Fin n) F V) (e : Fin n'' → V) (he : ∀ j, g (e j) = c'' j)
    (hc : bracket c (Fin.append (fun j => f (c' j)) e) = 1)
    (A D G : List V') (B E K : List V) (hn : A.length + D.length + G.length = n') :
    bracket c (A.map f ++ (B ++ (D.map f ++ (E ++ (G.map f ++ K))))).get =
      (-1) ^ (B.length * D.length + (B.length + E.length) * G.length) *
        (bracket c' (A ++ D ++ G).get * bracket c'' (B.map g ++ E.map g ++ K.map g).get) := by
  rw [bracket_swap_blocks]
  have h1 : A.map f ++ (D.map f ++ (B ++ (E ++ (G.map f ++ K)))) =
      (A ++ D).map f ++ ((B ++ E) ++ (G.map f ++ K)) := by simp
  rw [h1, bracket_swap_blocks]
  have h2 : (A ++ D).map f ++ (G.map f ++ (B ++ E ++ K)) =
      (A ++ D ++ G).map f ++ (B ++ E ++ K) := by simp
  rw [h2, bracket_append_of_exact f g hf hg hex c' c'' c e he hc _ _ (by simp [← hn, add_assoc]),
    List.map_append, List.map_append, List.length_map, List.length_map, List.length_append, pow_add]
  ring

end Blocks

section Degrees

variable {S : ShortComplex (ChainComplex (ModuleCat.{v} F) ℕ)}

/-- The first map of a short exact sequence of complexes is injective in every degree. -/
theorem injective_f (hS : S.ShortExact) (i : ℕ) : Function.Injective (S.f.f i).hom := by
  have := hS.mono_f
  exact (ModuleCat.mono_iff_injective (S.f.f i)).1 inferInstance

/-- The second map of a short exact sequence of complexes is surjective in every degree. -/
theorem surjective_g (hS : S.ShortExact) (i : ℕ) : Function.Surjective (S.g.f i).hom := by
  have := hS.epi_g
  exact (ModuleCat.epi_iff_surjective (S.g.f i)).1 inferInstance

/-- A short exact sequence of complexes is exact in every degree. -/
theorem range_eq_ker (hS : S.ShortExact) (i : ℕ) :
    LinearMap.range (S.f.f i).hom = LinearMap.ker (S.g.f i).hom :=
  ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (hS.exact.map (HomologicalComplex.eval (ModuleCat.{v} F) (ComplexShape.down ℕ) i)))

end Degrees

section Adapted

variable {S : ShortComplex (ChainComplex (ModuleCat.{u} F) ℕ)} (hS : S.ShortExact)
  {p q d : ℕ → ℕ}
  {a₁ : ∀ i, Module.Basis (Fin (d (i + 1) + p i)) F (S.X₁.homology i)}
  {a₂ : ∀ i, Module.Basis (Fin (p i + q i)) F (S.X₂.homology i)}
  {a₃ : ∀ i, Module.Basis (Fin (q i + d i)) F (S.X₃.homology i)}
  {U : ∀ i, Fin (p i) → S.X₁.homology i} {V : ∀ i, Fin (q i) → S.X₂.homology i}
  {X : ∀ i, Fin (d i) → S.X₃.homology i}

/-- Auxiliary choices for a sequence `b` do not depend on the cycles. -/
theorem isSplitting_of_cycles {C : ChainComplex (ModuleCat.{v} F) ℕ} {k r : ℕ → ℕ}
    {h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)} {b : ∀ i, Fin (r i) → C.X i}
    {z z' : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z)
    (hz : ∀ i j, (C.homologyπ i).hom (z' i j) = h i j) : IsSplitting C h b z' :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hz⟩

/-- Sequences `b_i` with `b_0` empty and cycles that represent the basis of the homology are
auxiliary choices as soon as the determinants `[∂(b_{i+1}) h_i b_i / c_i]` are not zero. -/
theorem isSplitting_of_bracket_ne_zero {C : ChainComplex (ModuleCat.{v} F) ℕ} {k r n : ℕ → ℕ}
    {h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin (k i) → C.cycles i} (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (hr : r 0 = 0)
    (hz : ∀ i j, (C.homologyπ i).hom (z i j) = h i j)
    (hb : ∀ i, bracket (c i) (juxtaposed C b z (i + 1) i) ≠ 0) : IsSplitting C h b z :=
  have hbasis := fun i => linearIndependent_and_span_of_bracket_ne_zero (c i) _ (hb i)
  ⟨hr, linearIndependent_boundary_of_adapted fun i => (hbasis i).1,
    range_d_le_span_of_adapted fun i => (hbasis i).2, hz⟩

include hS in
/-- The chain `∂ l` of a lift `l` of a cycle of `X₃` comes from a cycle of `X₁` that represents the
image under the connecting map. -/
theorem exists_cycle_connecting (i : ℕ) (z : S.X₃.cycles (i + 1)) (l : S.X₂.X (i + 1))
    (hl : (S.g.f (i + 1)).hom l = (S.X₃.iCycles (i + 1)).hom z) :
    ∃ w : S.X₁.cycles i, (S.f.f i).hom ((S.X₁.iCycles i).hom w) = (S.X₂.d (i + 1) i).hom l ∧
      (S.X₁.homologyπ i).hom w =
        (hS.δ (i + 1) i rfl).hom ((S.X₃.homologyπ (i + 1)).hom z) := by
  have hker : (S.X₂.d (i + 1) i).hom l ∈ LinearMap.range (S.f.f i).hom := by
    rw [range_eq_ker hS, LinearMap.mem_ker, ← d_f_apply S.g, hl, d_iCycles_apply]
  obtain ⟨x₁, hx₁⟩ := hker
  obtain ⟨w, hw, hw'⟩ := hS.moduleCat_δ_homologyπ (i + 1) i rfl z l x₁ hl hx₁
  exact ⟨w, by rw [hw, hx₁], hw'.symm⟩

include hS in
/-- **Adapted auxiliary choices.** Let the bases of the homologies of `X₁`, `X₂`, `X₃` consist of
the vectors `δ(X_{i+1}) U_i`, `f(U_i) V_i` and `g(V_i) X_i`. Auxiliary choices for the complexes
`X₁` and `X₃` give sequences for `X₂`, whose determinants are the products of those for `X₁` and
`X₃`, up to signs. -/
theorem exists_adapted_splittings
    (ha₁ : ∀ i, ⇑(a₁ i) = Fin.append (fun j => (hS.δ (i + 1) i rfl).hom (X (i + 1) j)) (U i))
    (ha₂ : ∀ i, ⇑(a₂ i) =
      Fin.append (fun j => (HomologicalComplex.homologyMap S.f i).hom (U i j)) (V i))
    (ha₃ : ∀ i, ⇑(a₃ i) =
      Fin.append (fun j => (HomologicalComplex.homologyMap S.g i).hom (V i j)) (X i))
    {n₁ n₂ n₃ : ℕ → ℕ} (c₁ : ∀ i, Module.Basis (Fin (n₁ i)) F (S.X₁.X i))
    (c₂ : ∀ i, Module.Basis (Fin (n₂ i)) F (S.X₂.X i))
    (c₃ : ∀ i, Module.Basis (Fin (n₃ i)) F (S.X₃.X i)) (e : ∀ i, Fin (n₃ i) → S.X₂.X i)
    (he : ∀ i j, (S.g.f i).hom (e i j) = c₃ i j)
    (hc : ∀ i, bracket (c₂ i) (Fin.append (fun j => (S.f.f i).hom (c₁ i j)) (e i)) = 1) :
    ∃ (r₁ r₃ : ℕ → ℕ) (b₁ : ∀ i, Fin (r₁ i) → S.X₁.X i) (b₃ : ∀ i, Fin (r₃ i) → S.X₃.X i)
      (b₂ : ∀ i, Fin (r₁ i + d i + r₃ i) → S.X₂.X i)
      (z₁ : ∀ i, Fin (d (i + 1) + p i) → S.X₁.cycles i) (z₂ : ∀ i, Fin (p i + q i) → S.X₂.cycles i)
      (z₃ : ∀ i, Fin (q i + d i) → S.X₃.cycles i),
      IsSplitting S.X₁ a₁ b₁ z₁ ∧ IsSplitting S.X₃ a₃ b₃ z₃ ∧
      (∀ i j, (S.X₂.homologyπ i).hom (z₂ i j) = a₂ i j) ∧
      ∀ i, bracket (c₂ i) (juxtaposed S.X₂ b₂ z₂ (i + 1) i) =
        (-1) ^ (r₃ (i + 1) * p i + (r₃ (i + 1) + q i) * r₁ i) *
          (bracket (c₁ i) (juxtaposed S.X₁ b₁ z₁ (i + 1) i) *
            bracket (c₃ i) (juxtaposed S.X₃ b₃ z₃ (i + 1) i)) := by
  have : ∀ i, Module.Finite F (S.X₁.X i) := fun i => Module.Finite.of_basis (c₁ i)
  have : ∀ i, Module.Finite F (S.X₃.X i) := fun i => Module.Finite.of_basis (c₃ i)
  obtain ⟨r₁, b₁, z₁', hs₁⟩ := exists_isSplitting S.X₁ a₁
  obtain ⟨r₃, b₃, z₃', hs₃⟩ := exists_isSplitting S.X₃ a₃
  -- cycles that represent the classes `V`, `X` and `U`
  choose zV hzV using fun i j => homologyπ_surjective S.X₂ i (V i j)
  choose zX hzX using fun i j => homologyπ_surjective S.X₃ i (X i j)
  choose zU hzU using fun i j => homologyπ_surjective S.X₁ i (U i j)
  -- lifts to the middle complex
  choose lX hlX using fun i j => surjective_g hS i ((S.X₃.iCycles i).hom (zX i j))
  choose l₃ hl₃ using fun i j => surjective_g hS i (b₃ i j)
  choose zD hzD hzD' using fun i (j : Fin (d (i + 1))) =>
    exists_cycle_connecting hS i (zX (i + 1) j) (lX (i + 1) j) (hlX (i + 1) j)
  refine ⟨r₁, r₃, b₁, b₃,
    fun i => Fin.append (Fin.append (fun j => (S.f.f i).hom (b₁ i j)) (lX i)) (l₃ i),
    fun i => Fin.append (zD i) (zU i),
    fun i => Fin.append (fun j => (HomologicalComplex.cyclesMap S.f i).hom (zU i j)) (zV i),
    fun i => Fin.append (fun j => (HomologicalComplex.cyclesMap S.g i).hom (zV i j)) (zX i),
    isSplitting_of_cycles hs₁ ?_, isSplitting_of_cycles hs₃ ?_, ?_, ?_⟩
  · intro i j
    rw [ha₁]
    induction j using Fin.addCases with
    | left j => simp [hzD', hzX]
    | right j => simp [hzU]
  · intro i j
    rw [ha₃]
    induction j using Fin.addCases with
    | left j => simp [homologyπ_cyclesMap_apply, hzV]
    | right j => simp [hzX]
  · intro i j
    rw [ha₂]
    induction j using Fin.addCases with
    | left j => simp [homologyπ_cyclesMap_apply, hzU]
    | right j => simp [hzV]
  · intro i
    rw [bracket_eq_bracket_ofFn (c₂ i), bracket_eq_bracket_ofFn (c₁ i),
      bracket_eq_bracket_ofFn (c₃ i)]
    have e₁ : ∀ j, (S.X₂.d (i + 1) i).hom ((S.f.f (i + 1)).hom (b₁ (i + 1) j)) =
        (S.f.f i).hom ((S.X₁.d (i + 1) i).hom (b₁ (i + 1) j)) := fun j => d_f_apply S.f _ _ _
    have e₃ : ∀ j, (S.g.f i).hom ((S.X₂.d (i + 1) i).hom (l₃ (i + 1) j)) =
        (S.X₃.d (i + 1) i).hom (b₃ (i + 1) j) := fun j => by rw [← d_f_apply S.g, hl₃]
    have hJ₂ : List.ofFn (juxtaposed S.X₂
          (fun i => Fin.append (Fin.append (fun j => (S.f.f i).hom (b₁ i j)) (lX i)) (l₃ i))
          (fun i => Fin.append (fun j => (HomologicalComplex.cyclesMap S.f i).hom (zU i j)) (zV i))
          (i + 1) i) =
        (List.ofFn (boundarySeq S.X₁ b₁ (i + 1) i) ++
            List.ofFn (fun j => (S.X₁.iCycles i).hom (zD i j))).map (S.f.f i).hom ++
          (List.ofFn (boundarySeq S.X₂ l₃ (i + 1) i) ++
            ((List.ofFn fun j => (S.X₁.iCycles i).hom (zU i j)).map (S.f.f i).hom ++
              (List.ofFn (fun j => (S.X₂.iCycles i).hom (zV i j)) ++
                ((List.ofFn (b₁ i)).map (S.f.f i).hom ++
                  (List.ofFn (lX i) ++ List.ofFn (l₃ i)))))) := by
      have h1 : boundarySeq S.X₂
          (fun i => Fin.append (Fin.append (fun j => (S.f.f i).hom (b₁ i j)) (lX i)) (l₃ i))
          (i + 1) i = Fin.append (Fin.append
            (fun j => (S.f.f i).hom (boundarySeq S.X₁ b₁ (i + 1) i j))
            (fun j => (S.f.f i).hom ((S.X₁.iCycles i).hom (zD i j))))
            (boundarySeq S.X₂ l₃ (i + 1) i) := by
        funext x
        induction x using Fin.addCases with
        | left x =>
          induction x using Fin.addCases with
          | left j => simp [boundarySeq, e₁]
          | right j => simp [boundarySeq, hzD]
        | right j => simp [boundarySeq]
      have h2 : (fun x => (S.X₂.iCycles i).hom (Fin.append
          (fun j => (HomologicalComplex.cyclesMap S.f i).hom (zU i j)) (zV i) x)) =
          Fin.append (fun j => (S.f.f i).hom ((S.X₁.iCycles i).hom (zU i j)))
            (fun j => (S.X₂.iCycles i).hom (zV i j)) := by
        funext x
        induction x using Fin.addCases with
        | left j => simp [iCycles_cyclesMap_apply]
        | right j => simp
      unfold juxtaposed
      rw [h1, h2]
      simp [List.ofFn_fin_append, List.map_ofFn, Function.comp_def]
    have hJ₁ : List.ofFn (juxtaposed S.X₁ b₁ (fun i => Fin.append (zD i) (zU i)) (i + 1) i) =
        (List.ofFn (boundarySeq S.X₁ b₁ (i + 1) i) ++
            List.ofFn (fun j => (S.X₁.iCycles i).hom (zD i j))) ++
          (List.ofFn fun j => (S.X₁.iCycles i).hom (zU i j)) ++ List.ofFn (b₁ i) := by
      have h2 : (fun x => (S.X₁.iCycles i).hom (Fin.append (zD i) (zU i) x)) =
          Fin.append (fun j => (S.X₁.iCycles i).hom (zD i j))
            (fun j => (S.X₁.iCycles i).hom (zU i j)) := by
        funext x
        induction x using Fin.addCases with
        | left j => simp
        | right j => simp
      unfold juxtaposed
      rw [h2]
      simp [List.ofFn_fin_append]
    have hJ₃ : List.ofFn (juxtaposed S.X₃ b₃ (fun i => Fin.append
          (fun j => (HomologicalComplex.cyclesMap S.g i).hom (zV i j)) (zX i)) (i + 1) i) =
        (List.ofFn (boundarySeq S.X₂ l₃ (i + 1) i)).map (S.g.f i).hom ++
          (List.ofFn (fun j => (S.X₂.iCycles i).hom (zV i j))).map (S.g.f i).hom ++
          (List.ofFn (lX i) ++ List.ofFn (l₃ i)).map (S.g.f i).hom := by
      have h2 : (fun x => (S.X₃.iCycles i).hom (Fin.append
          (fun j => (HomologicalComplex.cyclesMap S.g i).hom (zV i j)) (zX i) x)) =
          Fin.append (fun j => (S.g.f i).hom ((S.X₂.iCycles i).hom (zV i j)))
            (fun j => (S.g.f i).hom (lX i j)) := by
        funext x
        induction x using Fin.addCases with
        | left j => simp [iCycles_cyclesMap_apply]
        | right j => simp [hlX]
      have h3 : boundarySeq S.X₃ b₃ (i + 1) i =
          fun j => (S.g.f i).hom (boundarySeq S.X₂ l₃ (i + 1) i j) := by
        funext j
        simp [boundarySeq, e₃]
      have h4 : b₃ i = fun j => (S.g.f i).hom (l₃ i j) := funext fun j => (hl₃ i j).symm
      unfold juxtaposed
      rw [h2, h3, h4]
      simp [List.ofFn_fin_append, List.map_ofFn, Function.comp_def]
    have hn₁ : (List.ofFn (boundarySeq S.X₁ b₁ (i + 1) i) ++
          List.ofFn (fun j => (S.X₁.iCycles i).hom (zD i j))).length +
        (List.ofFn fun j => (S.X₁.iCycles i).hom (zU i j)).length + (List.ofFn (b₁ i)).length =
        n₁ i := by
      have := hs₁.card_eq c₁ i
      simp only [List.length_append, List.length_ofFn]
      omega
    rw [hJ₁, hJ₂, hJ₃, bracket_blocks (S.f.f i).hom (S.g.f i).hom (injective_f hS i)
      (surjective_g hS i) (range_eq_ker hS i) (c₁ i) (c₃ i) (c₂ i) (e i) (he i) (hc i) _ _ _ _ _ _
      hn₁]
    simp only [List.length_ofFn]

/-- The sign in the comparison of the torsions of the middle complex with those of the ends, for
adapted bases of the homology. -/
theorem exists_torsion_adapted (hd : d 0 = 0)
    (ha₁ : ∀ i, ⇑(a₁ i) = Fin.append (fun j => (hS.δ (i + 1) i rfl).hom (X (i + 1) j)) (U i))
    (ha₂ : ∀ i, ⇑(a₂ i) =
      Fin.append (fun j => (HomologicalComplex.homologyMap S.f i).hom (U i j)) (V i))
    (ha₃ : ∀ i, ⇑(a₃ i) =
      Fin.append (fun j => (HomologicalComplex.homologyMap S.g i).hom (V i j)) (X i))
    {n₁ n₂ n₃ : ℕ → ℕ} (c₁ : ∀ i, Module.Basis (Fin (n₁ i)) F (S.X₁.X i))
    (c₂ : ∀ i, Module.Basis (Fin (n₂ i)) F (S.X₂.X i))
    (c₃ : ∀ i, Module.Basis (Fin (n₃ i)) F (S.X₃.X i)) (e : ∀ i, Fin (n₃ i) → S.X₂.X i)
    (he : ∀ i j, (S.g.f i).hom (e i j) = c₃ i j)
    (hc : ∀ i, bracket (c₂ i) (Fin.append (fun j => (S.f.f i).hom (c₁ i j)) (e i)) = 1)
    (m : ℕ) (hm : ∀ i, m < i → n₂ i = 0) :
    ∃ r₁ r₃ : ℕ → ℕ, r₁ 0 = 0 ∧ r₃ 0 = 0 ∧
      (∀ i, n₁ i = r₁ (i + 1) + (d (i + 1) + p i) + r₁ i) ∧
      (∀ i, n₃ i = r₃ (i + 1) + (q i + d i) + r₃ i) ∧
      torsion S.X₂ c₂ a₂ =
        (-1) ^ (∑ i ∈ range (m + 1), (r₃ (i + 1) * p i + (r₃ (i + 1) + q i) * r₁ i)) *
          (torsion S.X₁ c₁ a₁ * torsion S.X₃ c₃ a₃) := by
  obtain ⟨r₁, r₃, b₁, b₃, b₂, z₁, z₂, z₃, hs₁, hs₃, hz₂, hbr⟩ :=
    exists_adapted_splittings hS ha₁ ha₂ ha₃ c₁ c₂ c₃ e he hc
  have hs₂ : IsSplitting S.X₂ a₂ b₂ z₂ := by
    refine isSplitting_of_bracket_ne_zero c₂ (by rw [hs₁.1, hs₃.1, hd]) hz₂ fun i => ?_
    rw [hbr]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (mul_ne_zero (hs₁.bracket_ne_zero c₁ i) (hs₃.bracket_ne_zero c₃ i))
  have hn : ∀ i, n₂ i = n₁ i + n₃ i := by
    intro i
    by_contra hne
    have h1 := hc i
    unfold bracket at h1
    rw [dif_neg hne] at h1
    exact zero_ne_one h1
  refine ⟨r₁, r₃, hs₁.1, hs₃.1, hs₁.card_eq c₁, hs₃.card_eq c₃, ?_⟩
  rw [torsion_eq_prod hs₂ c₂ m hm,
    torsion_eq_prod hs₁ c₁ m fun i hi => by have := hm i hi; have := hn i; omega,
    torsion_eq_prod hs₃ c₃ m fun i hi => by have := hm i hi; have := hn i; omega]
  rw [prod_congr rfl fun i _ => by
    rw [hbr i, mul_zpow, mul_zpow, neg_one_pow_zpow_neg_one_pow]]
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum]

end Adapted

/-- The exponent `θ(C, C') = ∑_i ((β_i(C) + 1) (β_i(C') + β_i(C'')) + β_{i-1}(C') β_i(C''))` in the
sign of the relative torsion, for complexes of length `m` with homology of the dimensions `k₁`, `k₂`
and `k₃`; only its parity is used. -/
def thetaExponent (m : ℕ) (k₁ k₂ k₃ : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (m + 1), ((∑ j ∈ range (i + 1), k₂ j + 1) *
    (∑ j ∈ range (i + 1), k₁ j + ∑ j ∈ range (i + 1), k₃ j) +
      (∑ j ∈ range i, k₁ j) * ∑ j ∈ range (i + 1), k₃ j)

/-- The exponent `ν(C, C') = ∑_i α_i(C'') α_{i-1}(C')`, for complexes `C'` and `C''` of length `m`
with chain spaces of the dimensions `n₁` and `n₃`; only its parity is used. -/
def nuExponent (m : ℕ) (n₁ n₃ : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (m + 1), (∑ j ∈ range (i + 1), n₃ j) * ∑ j ∈ range i, n₁ j

/-- Change of the bases of the homology, for bases that are indexed differently. -/
theorem torsion_eq_prod_bracket_mul (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k k' : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i))
    (h' : ∀ i, Module.Basis (Fin (k' i)) F (C.homology i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    torsion C c h' =
      (∏ i ∈ range (m + 1), bracket (h i) (h' i) ^ ((-1 : ℤ) ^ (i + 1))) * torsion C c h := by
  have hk : ∀ i, k i = k' i := fun i => by
    have h1 := Module.finrank_eq_card_basis (h i)
    have h2 := Module.finrank_eq_card_basis (h' i)
    simpa using h1.symm.trans h2
  obtain rfl : k = k' := funext hk
  rw [torsion_homology_basis_change C c h h' m hm]
  congr 2
  funext i
  unfold bracket
  rw [dif_pos rfl]
  rfl

/-- One step in the computation of the parity of the exponents. -/
theorem exponent_step (x y z a b c e p q : ZMod 2) :
    x * (b + c) + (z * p + (z + q) * x +
      (y + (a + e + p) + (z + (b + q + c))) * (a + e + p + (b + q + c) + e) +
      (y + (a + e + p)) * (a + e + p) + (z + (b + q + c)) * (b + q + c) +
      (z + (b + q + c)) * (x + a) +
      ((a + e + p + (b + q + c) + e + 1) * (a + e + p + (b + q + c)) + a * (b + q + c))) =
    y * (b + q + c + e) := by
  revert x y z a b c e p q
  decide

/-- The parity of the sum of the exponents. -/
theorem exponent_eq (r₁ r₃ p q d : ℕ → ℕ) (hr₁ : r₁ 0 = 0) (hr₃ : r₃ 0 = 0) (hd : d 0 = 0)
    {n₁ n₂ n₃ : ℕ → ℕ} (hn₁ : ∀ i, n₁ i = r₁ (i + 1) + (d (i + 1) + p i) + r₁ i)
    (hn₃ : ∀ i, n₃ i = r₃ (i + 1) + (q i + d i) + r₃ i) (hn₂ : ∀ i, n₂ i = n₁ i + n₃ i) (m : ℕ) :
    ((∑ i ∈ range (m + 1), (r₃ (i + 1) * p i + (r₃ (i + 1) + q i) * r₁ i) +
      signRefinedTorsion.exponent m n₂ (fun i => p i + q i) +
      signRefinedTorsion.exponent m n₁ (fun i => d (i + 1) + p i) +
      signRefinedTorsion.exponent m n₃ (fun i => q i + d i) + nuExponent m n₁ n₃ +
      thetaExponent m (fun i => d (i + 1) + p i) (fun i => p i + q i) (fun i => q i + d i) : ℕ) :
        ZMod 2) = r₁ (m + 1) * (∑ j ∈ range (m + 1), (q j + d j) + d (m + 1) : ℕ) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hA₁ : ∀ i, ((∑ j ∈ range i, n₁ j : ℕ) : ZMod 2) =
      r₁ i + (∑ j ∈ range i, (d (j + 1) + p j) : ℕ) := by
    intro i
    induction i with
    | zero => simp [hr₁]
    | succ i ih =>
      rw [sum_range_succ, sum_range_succ, Nat.cast_add, ih, hn₁]
      push_cast
      linear_combination (r₁ i : ZMod 2) * h2
  have hA₃ : ∀ i, ((∑ j ∈ range i, n₃ j : ℕ) : ZMod 2) =
      r₃ i + (∑ j ∈ range i, (q j + d j) : ℕ) := by
    intro i
    induction i with
    | zero => simp [hr₃]
    | succ i ih =>
      rw [sum_range_succ, sum_range_succ, Nat.cast_add, ih, hn₃]
      push_cast
      linear_combination (r₃ i : ZMod 2) * h2
  have hA₂ : ∀ i, ((∑ j ∈ range i, n₂ j : ℕ) : ZMod 2) =
      (∑ j ∈ range i, n₁ j : ℕ) + (∑ j ∈ range i, n₃ j : ℕ) := by
    intro i
    rw [← Nat.cast_add, ← sum_add_distrib]
    simp only [hn₂]
  have hB₂ : ∀ i, ((∑ j ∈ range i, (p j + q j) : ℕ) : ZMod 2) =
      (∑ j ∈ range i, (d (j + 1) + p j) : ℕ) + (∑ j ∈ range i, (q j + d j) : ℕ) + d i := by
    intro i
    induction i with
    | zero => simp [hd]
    | succ i ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ, Nat.cast_add, ih]
      push_cast
      linear_combination (- d (i + 1) : ZMod 2) * h2
  unfold signRefinedTorsion.exponent nuExponent thetaExponent
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  generalize m + 1 = M
  induction M with
  | zero => simp [hr₁]
  | succ M ih =>
    rw [sum_range_succ, Nat.cast_add, ih]
    have h := exponent_step (r₁ M) (r₁ (M + 1)) (r₃ (M + 1)) (∑ j ∈ range M, (d (j + 1) + p j) : ℕ)
      (∑ j ∈ range M, (q j + d j) : ℕ) (d M) (d (M + 1)) (p M) (q M)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hA₂, hA₁, hA₃, hB₂]
    simp only [sum_range_succ _ M, Nat.cast_add]
    linear_combination h

/-- An isomorphism preserves determinants. -/
theorem bracket_map {V W : Type v} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (e : V ≃ₗ[F] W) {n N : ℕ} (c : Module.Basis (Fin n) F V) (v : Fin N → V) :
    bracket (c.map e) (fun j => e (v j)) = bracket c v := by
  unfold bracket
  split
  · rw [Module.Basis.det_map]
    congr 1
    funext j
    simp
  · rfl

/-- The basis `∂(b_{n+1}) b_n` of a chain space of an acyclic complex, carried along an
isomorphism. -/
theorem coe_basis_map {H : ChainComplex (ModuleCat.{v} F) ℕ} {r : ℕ → ℕ}
    {h : ∀ i, Module.Basis (Fin 0) F (H.homology i)} {b : ∀ i, Fin (r i) → H.X i}
    {z : ∀ i, Fin 0 → H.cycles i} (hs : IsSplitting H h b z) (n : ℕ) {W : Type v} [AddCommGroup W]
    [Module F W] (e : H.X n ≃ₗ[F] W) : ⇑((hs.basis n).map e) =
      Fin.append (fun j => e ((H.d (n + 1) n).hom (b (n + 1) j))) (fun j => e (b n j)) := by
  funext x
  rw [Module.Basis.map_apply, hs.coe_basis, juxtaposed_eq_append]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) x
  · refine (congrArg e (Fin.append_left _ _ j)).trans ?_
    exact (Fin.append_left (fun j => e (boundarySeq H b (n + 1) n j)) (fun j => e (b n j)) j).symm
  · refine (congrArg e (Fin.append_right _ _ j)).trans ?_
    exact (Fin.append_right (fun j => e (boundarySeq H b (n + 1) n j)) (fun j => e (b n j)) j).symm

/-- A product over three residue classes. -/
theorem prod_range_three_mul {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∏ n ∈ range (3 * m), f n = ∏ i ∈ range m, (f (3 * i) * f (3 * i + 1) * f (3 * i + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← ih, show 3 * (m + 1) = 3 * m + 1 + 1 + 1 from rfl, prod_range_succ,
      prod_range_succ, prod_range_succ, mul_assoc, mul_assoc, mul_assoc]

/-- The signs in the formula for the relative torsion. -/
theorem relativeTorsion_aux {P₁ P₂ P₃ T₁ T₂ T₃ : F} (s N₁ N₂ N₃ θ ν : ℕ)
    (h : Even (s + N₂ + N₁ + N₃ + ν + θ)) (h₁ : P₁ * T₁ ≠ 0) (h₂ : P₂ * T₂ ≠ 0) (h₃ : P₃ * T₃ ≠ 0)
    (ht : P₂ * T₂ = (-1) ^ s * (P₁ * T₁ * (P₃ * T₃))) :
    (-1) ^ θ * (P₃ * P₂⁻¹ * P₁) =
      (-1) ^ ν * ((-1) ^ N₂ * T₂ / ((-1) ^ N₁ * T₁ * ((-1) ^ N₃ * T₃))) := by
  have hP₂ := left_ne_zero_of_mul h₂
  have hT₁ := right_ne_zero_of_mul h₁
  have hT₃ := right_ne_zero_of_mul h₃
  have hsign : (-1 : F) ^ θ * (-1) ^ N₁ * (-1) ^ N₃ = (-1) ^ ν * (-1) ^ N₂ * (-1) ^ s := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    refine neg_one_pow_congr ?_
    have : s + N₂ + N₁ + N₃ + ν + θ = (θ + N₁ + N₃) + (ν + N₂ + s) := by ring
    rwa [this, Nat.even_add] at h
  have hT₂ : T₂ = P₂⁻¹ * ((-1) ^ s * (P₁ * T₁ * (P₃ * T₃))) := by rw [← ht]; field_simp
  rw [mul_div_assoc', eq_div_iff (by simp [hT₁, hT₃]), hT₂]
  linear_combination (P₃ * P₂⁻¹ * P₁ * T₁ * T₃) * hsign

section Core

variable {S : ShortComplex (ChainComplex (ModuleCat.{u} F) ℕ)}

/-- The formula for the relative torsion, for a chain complex `H` that is identified with the
homology sequence. -/
theorem relativeTorsion_eq_of_equiv (hS : S.ShortExact) (H : ChainComplex (ModuleCat.{u} F) ℕ)
    (hH : H.Acyclic)
    (e₁ : ∀ i, H.X (3 * i + 2) ≃ₗ[F] S.X₁.homology i)
    (e₂ : ∀ i, H.X (3 * i + 1) ≃ₗ[F] S.X₂.homology i)
    (e₃ : ∀ i, H.X (3 * i) ≃ₗ[F] S.X₃.homology i)
    (hg : ∀ i x, e₃ i ((H.d (3 * i + 1) (3 * i)).hom x) =
      (HomologicalComplex.homologyMap S.g i).hom (e₂ i x))
    (hf : ∀ i x, e₂ i ((H.d (3 * i + 2) (3 * i + 1)).hom x) =
      (HomologicalComplex.homologyMap S.f i).hom (e₁ i x))
    (hδ : ∀ i x, e₁ i ((H.d (3 * i + 3) (3 * i + 2)).hom x) =
      (hS.δ (i + 1) i rfl).hom (e₃ (i + 1) x))
    {N : ℕ → ℕ} (a : ∀ n, Module.Basis (Fin (N n)) F (H.X n))
    {n₁ n₂ n₃ : ℕ → ℕ} (c₁ : ∀ i, Module.Basis (Fin (n₁ i)) F (S.X₁.X i))
    (c₂ : ∀ i, Module.Basis (Fin (n₂ i)) F (S.X₂.X i))
    (c₃ : ∀ i, Module.Basis (Fin (n₃ i)) F (S.X₃.X i)) (e : ∀ i, Fin (n₃ i) → S.X₂.X i)
    (he : ∀ i j, (S.g.f i).hom (e i j) = c₃ i j)
    (hc : ∀ i, bracket (c₂ i) (Fin.append (fun j => (S.f.f i).hom (c₁ i j)) (e i)) = 1)
    (m : ℕ) (hm : ∀ i, m < i → n₂ i = 0) :
    (-1) ^ thetaExponent m (fun i => N (3 * i + 2)) (fun i => N (3 * i + 1)) (fun i => N (3 * i)) *
        acyclicTorsion H a =
      (-1) ^ nuExponent m n₁ n₃ *
        (signRefinedTorsion m S.X₂ c₂ (fun i => (a (3 * i + 1)).map (e₂ i)) /
          (signRefinedTorsion m S.X₁ c₁ (fun i => (a (3 * i + 2)).map (e₁ i)) *
            signRefinedTorsion m S.X₃ c₃ (fun i => (a (3 * i)).map (e₃ i)))) := by
  have : ∀ n, Module.Finite F (H.X n) := fun n => Module.Finite.of_basis (a n)
  obtain ⟨r, b, z, hs⟩ := exists_isSplitting H (emptyHomologyBasis H hH)
  have ha : ∀ n, N n = r (n + 1) + r n := hs.card_eq a
  -- the adapted bases of the homology
  have ha₁ : ∀ i, ⇑((hs.basis (3 * i + 2)).map (e₁ i)) =
      Fin.append (fun j => (hS.δ (i + 1) i rfl).hom (e₃ (i + 1) (b (3 * (i + 1)) j)))
        (fun j => e₁ i (b (3 * i + 2) j)) := fun i =>
    (coe_basis_map hs _ (e₁ i)).trans (congrArg₂ _ (funext fun _ => hδ i _) rfl)
  have ha₂ : ∀ i, ⇑((hs.basis (3 * i + 1)).map (e₂ i)) =
      Fin.append (fun j => (HomologicalComplex.homologyMap S.f i).hom (e₁ i (b (3 * i + 2) j)))
        (fun j => e₂ i (b (3 * i + 1) j)) := fun i =>
    (coe_basis_map hs _ (e₂ i)).trans (congrArg₂ _ (funext fun _ => hf i _) rfl)
  have ha₃ : ∀ i, ⇑((hs.basis (3 * i)).map (e₃ i)) =
      Fin.append (fun j => (HomologicalComplex.homologyMap S.g i).hom (e₂ i (b (3 * i + 1) j)))
        (fun j => e₃ i (b (3 * i) j)) := fun i =>
    (coe_basis_map hs _ (e₃ i)).trans (congrArg₂ _ (funext fun _ => hg i _) rfl)
  obtain ⟨r₁, r₃, hr₁, hr₃, hn₁, hn₃, ht⟩ := exists_torsion_adapted hS (d := fun i => r (3 * i))
    (p := fun i => r (3 * i + 2)) (q := fun i => r (3 * i + 1)) hs.1 ha₁ ha₂ ha₃ c₁ c₂ c₃ e he hc
    m hm
  obtain rfl : N = fun n => r (n + 1) + r n := funext ha
  have hn₂ : ∀ i, n₂ i = n₁ i + n₃ i := by
    intro i
    by_contra hne
    have h1 := hc i
    unfold bracket at h1
    rw [dif_neg hne] at h1
    exact zero_ne_one h1
  have hm₁ : ∀ i, m < i → n₁ i = 0 := fun i hi => by have := hm i hi; have := hn₂ i; omega
  have hm₃ : ∀ i, m < i → n₃ i = 0 := fun i hi => by have := hm i hi; have := hn₂ i; omega
  -- the torsion of the homology sequence
  have hHm : ∀ n, 3 * m + 2 < n → r (n + 1) + r n = 0 := by
    intro n hn
    obtain ⟨i, hi⟩ : ∃ i, n = 3 * i ∨ n = 3 * i + 1 ∨ n = 3 * i + 2 := ⟨n / 3, by omega⟩
    have h1 := hn₁ i
    have h3 := hn₃ i
    rw [hm₁ i (by omega)] at h1
    rw [hm₃ i (by omega)] at h3
    rw [show 3 * (i + 1) = 3 * i + 2 + 1 by ring] at h1
    rcases hi with rfl | rfl | rfl
    · omega
    · rw [show 3 * i + 1 + 1 = 3 * i + 2 by ring]
      omega
    · omega
  have hHt : acyclicTorsion H a =
      (∏ i ∈ range (m + 1), bracket ((a (3 * i)).map (e₃ i)) ((hs.basis (3 * i)).map (e₃ i)) ^
          ((-1 : ℤ) ^ (i + 1))) *
        (∏ i ∈ range (m + 1), bracket ((a (3 * i + 1)).map (e₂ i))
          ((hs.basis (3 * i + 1)).map (e₂ i)) ^ ((-1 : ℤ) ^ (i + 1)))⁻¹ *
        ∏ i ∈ range (m + 1), bracket ((a (3 * i + 2)).map (e₁ i))
          ((hs.basis (3 * i + 2)).map (e₁ i)) ^ ((-1 : ℤ) ^ (i + 1)) := by
    unfold acyclicTorsion
    rw [dif_pos hH, torsion_eq_prod hs a (3 * m + 2) hHm, show 3 * m + 2 + 1 = 3 * (m + 1) by ring,
      prod_range_three_mul, prod_mul_distrib, prod_mul_distrib, ← prod_inv_distrib]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
    · refine prod_congr rfl fun i _ => ?_
      rw [show (-1 : ℤ) ^ (3 * i + 1) = (-1) ^ (i + 1) by
        rw [show 3 * i + 1 = 2 * i + (i + 1) by ring, pow_add, pow_mul]; simp]
      congr 1
      rw [← hs.coe_basis]
      exact (bracket_map (e₃ i) _ _).symm
    · refine prod_congr rfl fun i _ => ?_
      rw [show (-1 : ℤ) ^ (3 * i + 1 + 1) = -(-1) ^ (i + 1) by
        rw [show 3 * i + 1 + 1 = 2 * i + (i + 1) + 1 by ring, pow_succ, pow_add, pow_mul]; simp,
        zpow_neg]
      congr 2
      rw [← hs.coe_basis]
      exact (bracket_map (e₂ i) _ _).symm
    · refine prod_congr rfl fun i _ => ?_
      rw [show (-1 : ℤ) ^ (3 * i + 2 + 1) = (-1) ^ (i + 1) by
        rw [show 3 * i + 2 + 1 = 2 * (i + 1) + (i + 1) by ring, pow_add, pow_mul]; simp]
      congr 1
      rw [← hs.coe_basis]
      exact (bracket_map (e₁ i) _ _).symm
  rw [hHt]
  have t₁ := torsion_eq_prod_bracket_mul S.X₁ c₁ (fun i => (a (3 * i + 2)).map (e₁ i))
    (fun i => (hs.basis (3 * i + 2)).map (e₁ i)) m hm₁
  have t₂ := torsion_eq_prod_bracket_mul S.X₂ c₂ (fun i => (a (3 * i + 1)).map (e₂ i))
    (fun i => (hs.basis (3 * i + 1)).map (e₂ i)) m hm
  have t₃ := torsion_eq_prod_bracket_mul S.X₃ c₃ (fun i => (a (3 * i)).map (e₃ i))
    (fun i => (hs.basis (3 * i)).map (e₃ i)) m hm₃
  have u₁ := torsion_ne_zero S.X₁ c₁ (fun i => (hs.basis (3 * i + 2)).map (e₁ i)) m hm₁
  have u₂ := torsion_ne_zero S.X₂ c₂ (fun i => (hs.basis (3 * i + 1)).map (e₂ i)) m hm
  have u₃ := torsion_ne_zero S.X₃ c₃ (fun i => (hs.basis (3 * i)).map (e₃ i)) m hm₃
  have hpar := exponent_eq r₁ r₃ (fun i => r (3 * i + 2)) (fun i => r (3 * i + 1))
    (fun i => r (3 * i)) hr₁ hr₃ hs.1 hn₁ hn₃ hn₂ m
  have hr₁m : r₁ (m + 1) = 0 := by
    have := hn₁ (m + 1)
    rw [hm₁ _ m.lt_succ_self] at this
    omega
  rw [hr₁m, Nat.cast_zero, zero_mul, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd] at hpar
  unfold signRefinedTorsion
  rw [if_pos hm, if_pos hm₁, if_pos hm₃]
  rw [t₁, t₂, t₃] at ht
  rw [t₁] at u₁
  rw [t₂] at u₂
  rw [t₃] at u₃
  exact relativeTorsion_aux _ _ _ _ _ _ hpar u₁ u₂ u₃ ht

/-- The sign-refined torsion does not depend on the way in which the bases of the homology are
indexed. -/
theorem signRefinedTorsion_eq_of_basis_eq (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k k' : ℕ → ℕ}
    (m : ℕ) (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    {h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)}
    {h' : ∀ i, Module.Basis (Fin (k' i)) F (C.homology i)}
    (hh : ∀ i, ∃ hk : k i = k' i, ∀ j, h i j = h' i (Fin.cast hk j)) :
    signRefinedTorsion m C c h = signRefinedTorsion m C c h' := by
  obtain rfl : k = k' := funext fun i => (hh i).1
  congr 1
  funext i
  exact Module.Basis.eq_of_apply_eq (hh i).2

/-- The relative torsion `τ(C' ⊂ C) = (-1)^θ τ(H)` of a short exact sequence
`0 → C' → C → C'' → 0` of chain complexes of length `m` with based homology, where `H` is the
homology sequence. -/
noncomputable def relativeTorsion (m : ℕ) (hS : S.ShortExact) {k₁ k₂ k₃ : ℕ → ℕ}
    (h₁ : ∀ i, Module.Basis (Fin (k₁ i)) F (S.X₁.homology i))
    (h₂ : ∀ i, Module.Basis (Fin (k₂ i)) F (S.X₂.homology i))
    (h₃ : ∀ i, Module.Basis (Fin (k₃ i)) F (S.X₃.homology i)) : F :=
  (-1) ^ thetaExponent m k₁ k₂ k₃ *
    acyclicTorsion (HomologySequence.complex hS) (HomologySequence.basis h₁ h₂ h₃)

/-- **The relative torsion from the sign-refined torsions.** Let the chain spaces of `C'`, `C` and
`C''` have compatible bases: the basis of `C_i` is equivalent to that of `C'_i` followed by a lift
of that of `C''_i`. Then `τ(C' ⊂ C) = (-1)^ν τˇ(C) / (τˇ(C') τˇ(C''))`. -/
theorem relativeTorsion_eq (hS : S.ShortExact) {k₁ k₂ k₃ : ℕ → ℕ}
    (h₁ : ∀ i, Module.Basis (Fin (k₁ i)) F (S.X₁.homology i))
    (h₂ : ∀ i, Module.Basis (Fin (k₂ i)) F (S.X₂.homology i))
    (h₃ : ∀ i, Module.Basis (Fin (k₃ i)) F (S.X₃.homology i)) {n₁ n₂ n₃ : ℕ → ℕ}
    (c₁ : ∀ i, Module.Basis (Fin (n₁ i)) F (S.X₁.X i))
    (c₂ : ∀ i, Module.Basis (Fin (n₂ i)) F (S.X₂.X i))
    (c₃ : ∀ i, Module.Basis (Fin (n₃ i)) F (S.X₃.X i)) (e : ∀ i, Fin (n₃ i) → S.X₂.X i)
    (he : ∀ i j, (S.g.f i).hom (e i j) = c₃ i j)
    (hc : ∀ i, bracket (c₂ i) (Fin.append (fun j => (S.f.f i).hom (c₁ i j)) (e i)) = 1)
    (m : ℕ) (hm : ∀ i, m < i → n₂ i = 0) :
    relativeTorsion m hS h₁ h₂ h₃ =
      (-1) ^ nuExponent m n₁ n₃ *
        (signRefinedTorsion m S.X₂ c₂ h₂ /
          (signRefinedTorsion m S.X₁ c₁ h₁ * signRefinedTorsion m S.X₃ c₃ h₃)) := by
  have q₁ := HomologySequence.equiv₁_basis h₁ h₂ h₃
  have q₂ := HomologySequence.equiv₂_basis h₁ h₂ h₃
  have q₃ := HomologySequence.equiv₃_basis h₁ h₂ h₃
  have hd := HomologySequence.complex_d hS
  have key := relativeTorsion_eq_of_equiv hS (HomologySequence.complex hS)
    (HomologySequence.acyclic hS) (HomologySequence.equiv₁ _ _ _) (HomologySequence.equiv₂ _ _ _)
    (HomologySequence.equiv₃ _ _ _)
    (fun i x => by rw [hd]; exact HomologySequence.equiv₃_map _ _ _ i x)
    (fun i x => by rw [hd]; exact HomologySequence.equiv₂_map _ _ _ i x)
    (fun i x => by rw [hd]; exact HomologySequence.equiv₁_map _ _ _ i x)
    (HomologySequence.basis h₁ h₂ h₃) c₁ c₂ c₃ e he hc m hm
  rw [signRefinedTorsion_eq_of_basis_eq S.X₁ m c₁ q₁,
    signRefinedTorsion_eq_of_basis_eq S.X₂ m c₂ q₂,
    signRefinedTorsion_eq_of_basis_eq S.X₃ m c₃ q₃] at key
  rw [← key]
  unfold relativeTorsion
  rw [funext fun i => (q₁ i).1, funext fun i => (q₂ i).1, funext fun i => (q₃ i).1]

end Core

end Checks.RelativeTorsion
