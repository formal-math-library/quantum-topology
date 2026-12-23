/-
The long exact homology sequence of a short exact sequence of chain complexes, as a chain complex.
-/
import Canon.Lemmas.Homology.ConnectingMapRepresentative
import Canon.Lemmas.Torsion.Bridge

/-!
# The homology sequence as a chain complex

Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence of chain complexes of vector spaces. Its long
exact homology sequence

`⋯ → H_1(X₃) → H_0(X₁) → H_0(X₂) → H_0(X₃)`

is read as a chain complex `Checks.HomologySequence.complex`, with `H_0(X₃)` in degree `0`: the
spaces `H_i(X₃)`, `H_i(X₂)`, `H_i(X₁)` have the degrees `3 i`, `3 i + 1`, `3 i + 2`. The complex is
acyclic (`Checks.HomologySequence.acyclic`), and bases of the three homologies give bases of its
chain spaces (`Checks.HomologySequence.basis`).

The constructions are made for arbitrary sequences `⋯ → C 1 → A 0 → B 0 → C 0` of vector spaces, by
recursion in steps of three.
-/

open CategoryTheory

universe u

namespace Checks.HomologySequence

variable {F : Type u} [Field F]

/-- The spaces `C 0, B 0, A 0, C 1, B 1, A 1, …`, in this order. -/
def space (A B C : ℕ → ModuleCat.{u} F) : ℕ → ModuleCat.{u} F
  | 0 => C 0
  | 1 => B 0
  | 2 => A 0
  | n + 3 => space (fun i => A (i + 1)) (fun i => B (i + 1)) (fun i => C (i + 1)) n

/-- The dimensions of the spaces `C 0, B 0, A 0, C 1, B 1, A 1, …`, from those of the three
sequences. -/
def dim (a b c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c 0
  | 1 => b 0
  | 2 => a 0
  | n + 3 => dim (fun i => a (i + 1)) (fun i => b (i + 1)) (fun i => c (i + 1)) n

/-- The maps of the sequence `⋯ → C 1 → A 0 → B 0 → C 0`. -/
def map {A B C : ℕ → ModuleCat.{u} F} (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i)
    (δ : ∀ i, C (i + 1) ⟶ A i) : ∀ n, space A B C (n + 1) ⟶ space A B C n
  | 0 => g 0
  | 1 => f 0
  | 2 => δ 0
  | n + 3 => map (A := fun i => A (i + 1)) (B := fun i => B (i + 1)) (C := fun i => C (i + 1))
      (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i => δ (i + 1)) n

/-- Consecutive maps compose to zero when those of the given sequences do. -/
theorem map_comp_map {A B C : ℕ → ModuleCat.{u} F} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ C i}
    {δ : ∀ i, C (i + 1) ⟶ A i} (hfg : ∀ i, f i ≫ g i = 0) (hgδ : ∀ i, g (i + 1) ≫ δ i = 0)
    (hδf : ∀ i, δ i ≫ f i = 0) : ∀ n, map f g δ (n + 1) ≫ map f g δ n = 0
  | 0 => hfg 0
  | 1 => hδf 0
  | 2 => hgδ 0
  | n + 3 => map_comp_map (A := fun i => A (i + 1)) (B := fun i => B (i + 1))
      (C := fun i => C (i + 1)) (fun i => hfg (i + 1)) (fun i => hgδ (i + 1))
      (fun i => hδf (i + 1)) n

/-- The sequence is exact when the given sequences are. -/
theorem exists_map_eq {A B C : ℕ → ModuleCat.{u} F} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ C i}
    {δ : ∀ i, C (i + 1) ⟶ A i} (hfg : ∀ i x, (g i).hom x = 0 → ∃ y, (f i).hom y = x)
    (hgδ : ∀ i x, (δ i).hom x = 0 → ∃ y, (g (i + 1)).hom y = x)
    (hδf : ∀ i x, (f i).hom x = 0 → ∃ y, (δ i).hom y = x) :
    ∀ n x, (map f g δ n).hom x = 0 → ∃ y, (map f g δ (n + 1)).hom y = x
  | 0 => hfg 0
  | 1 => hδf 0
  | 2 => hgδ 0
  | n + 3 => exists_map_eq (A := fun i => A (i + 1)) (B := fun i => B (i + 1))
      (C := fun i => C (i + 1)) (fun i => hfg (i + 1)) (fun i => hgδ (i + 1))
      (fun i => hδf (i + 1)) n

/-- The identification of the space of degree `3 i` with `C i`. -/
def equiv₃ (A B C : ℕ → ModuleCat.{u} F) : ∀ i, space A B C (3 * i) ≃ₗ[F] C i
  | 0 => LinearEquiv.refl F (C 0)
  | i + 1 => equiv₃ (fun i => A (i + 1)) (fun i => B (i + 1)) (fun i => C (i + 1)) i

/-- The identification of the space of degree `3 i + 1` with `B i`. -/
def equiv₂ (A B C : ℕ → ModuleCat.{u} F) : ∀ i, space A B C (3 * i + 1) ≃ₗ[F] B i
  | 0 => LinearEquiv.refl F (B 0)
  | i + 1 => equiv₂ (fun i => A (i + 1)) (fun i => B (i + 1)) (fun i => C (i + 1)) i

/-- The identification of the space of degree `3 i + 2` with `A i`. -/
def equiv₁ (A B C : ℕ → ModuleCat.{u} F) : ∀ i, space A B C (3 * i + 2) ≃ₗ[F] A i
  | 0 => LinearEquiv.refl F (A 0)
  | i + 1 => equiv₁ (fun i => A (i + 1)) (fun i => B (i + 1)) (fun i => C (i + 1)) i

section Maps

variable {A B C : ℕ → ModuleCat.{u} F} (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i)
  (δ : ∀ i, C (i + 1) ⟶ A i)

/-- The map of degree `3 i` is `g i`. -/
theorem equiv₃_map : ∀ i x, equiv₃ A B C i ((map f g δ (3 * i)).hom x) =
    (g i).hom (equiv₂ A B C i x) := by
  intro i
  induction i generalizing A B C with
  | zero => exact fun _ => rfl
  | succ i ih => exact ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i => δ (i + 1))

/-- The map of degree `3 i + 1` is `f i`. -/
theorem equiv₂_map : ∀ i x, equiv₂ A B C i ((map f g δ (3 * i + 1)).hom x) =
    (f i).hom (equiv₁ A B C i x) := by
  intro i
  induction i generalizing A B C with
  | zero => exact fun _ => rfl
  | succ i ih => exact ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i => δ (i + 1))

/-- The map of degree `3 i + 2` is `δ i`. -/
theorem equiv₁_map : ∀ i x, equiv₁ A B C i ((map f g δ (3 * i + 2)).hom x) =
    (δ i).hom (equiv₃ A B C (i + 1) x) := by
  intro i
  induction i generalizing A B C with
  | zero => exact fun _ => rfl
  | succ i ih => exact ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i => δ (i + 1))

end Maps

/-- Bases of the three sequences of spaces give bases of the spaces of the long sequence. -/
def basis {A B C : ℕ → ModuleCat.{u} F} {a b c : ℕ → ℕ} (hA : ∀ i, Module.Basis (Fin (a i)) F (A i))
    (hB : ∀ i, Module.Basis (Fin (b i)) F (B i)) (hC : ∀ i, Module.Basis (Fin (c i)) F (C i)) :
    ∀ n, Module.Basis (Fin (dim a b c n)) F (space A B C n)
  | 0 => hC 0
  | 1 => hB 0
  | 2 => hA 0
  | n + 3 => basis (A := fun i => A (i + 1)) (B := fun i => B (i + 1)) (C := fun i => C (i + 1))
      (a := fun i => a (i + 1)) (b := fun i => b (i + 1)) (c := fun i => c (i + 1))
      (fun i => hA (i + 1)) (fun i => hB (i + 1)) (fun i => hC (i + 1)) n

section Bases

variable {A B C : ℕ → ModuleCat.{u} F} {a b c : ℕ → ℕ}
  (hA : ∀ i, Module.Basis (Fin (a i)) F (A i)) (hB : ∀ i, Module.Basis (Fin (b i)) F (B i))
  (hC : ∀ i, Module.Basis (Fin (c i)) F (C i))

/-- The basis of degree `3 i` is that of `C i`. -/
theorem equiv₃_basis : ∀ i, ∃ h : dim a b c (3 * i) = c i, ∀ j,
    equiv₃ A B C i (basis hA hB hC (3 * i) j) = hC i (Fin.cast h j) := by
  intro i
  induction i generalizing A B C a b c with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ i ih => exact ih (fun i => hA (i + 1)) (fun i => hB (i + 1)) (fun i => hC (i + 1))

/-- The basis of degree `3 i + 1` is that of `B i`. -/
theorem equiv₂_basis : ∀ i, ∃ h : dim a b c (3 * i + 1) = b i, ∀ j,
    equiv₂ A B C i (basis hA hB hC (3 * i + 1) j) = hB i (Fin.cast h j) := by
  intro i
  induction i generalizing A B C a b c with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ i ih => exact ih (fun i => hA (i + 1)) (fun i => hB (i + 1)) (fun i => hC (i + 1))

/-- The basis of degree `3 i + 2` is that of `A i`. -/
theorem equiv₁_basis : ∀ i, ∃ h : dim a b c (3 * i + 2) = a i, ∀ j,
    equiv₁ A B C i (basis hA hB hC (3 * i + 2) j) = hA i (Fin.cast h j) := by
  intro i
  induction i generalizing A B C a b c with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ i ih => exact ih (fun i => hA (i + 1)) (fun i => hB (i + 1)) (fun i => hC (i + 1))

end Bases

section Complex

variable {S : ShortComplex (ChainComplex (ModuleCat.{u} F) ℕ)} (hS : S.ShortExact)

/-- The long exact homology sequence `⋯ → H_1(X₃) → H_0(X₁) → H_0(X₂) → H_0(X₃)` of a short exact
sequence `0 → X₁ → X₂ → X₃ → 0` of chain complexes, as a chain complex with `H_0(X₃)` in degree
`0`. -/
noncomputable def complex : ChainComplex (ModuleCat.{u} F) ℕ :=
  ChainComplex.of
    (space (fun i => S.X₁.homology i) (fun i => S.X₂.homology i) fun i => S.X₃.homology i)
    (map (fun i => HomologicalComplex.homologyMap S.f i)
      (fun i => HomologicalComplex.homologyMap S.g i) fun i => hS.δ (i + 1) i rfl)
    (map_comp_map (fun i => by
        rw [← HomologicalComplex.homologyMap_comp, S.zero, HomologicalComplex.homologyMap_zero])
      (fun i => hS.comp_δ (i + 1) i rfl) fun i => hS.δ_comp (i + 1) i rfl)

include hS in
/-- Every homology class of degree `0` of `X₃` comes from `X₂`. -/
theorem exists_homologyMap_eq (x : S.X₃.homology 0) :
    ∃ y, (HomologicalComplex.homologyMap S.g 0).hom y = x := by
  obtain ⟨z, rfl⟩ := Torsion.homologyπ_surjective S.X₃ 0 x
  have := hS.epi_g
  obtain ⟨l, hl⟩ :=
    (ModuleCat.epi_iff_surjective (S.g.f 0)).1 inferInstance ((S.X₃.iCycles 0).hom z)
  obtain ⟨w, rfl⟩ := Torsion.exists_cycle_zero S.X₂ l
  refine ⟨(S.X₂.homologyπ 0).hom w, ?_⟩
  rw [← Torsion.homologyπ_cyclesMap_apply]
  congr 1
  apply Torsion.iCycles_injective
  rw [Torsion.iCycles_cyclesMap_apply, hl]

/-- The differentials of the homology sequence. -/
theorem complex_d (n : ℕ) : (complex hS).d (n + 1) n =
    map (fun i => HomologicalComplex.homologyMap S.f i)
      (fun i => HomologicalComplex.homologyMap S.g i) (fun i => hS.δ (i + 1) i rfl) n :=
  ChainComplex.of_d _ _ n

/-- The homology sequence is exact. -/
theorem acyclic : (complex hS).Acyclic := by
  refine Torsion.acyclic_of_subsingleton_homology _ fun n => subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨z, rfl⟩ := Torsion.homologyπ_surjective _ n x
  rw [Torsion.homologyπ_eq_zero_iff, complex_d]
  cases n with
  | zero => exact exists_homologyMap_eq hS _
  | succ n =>
    refine exists_map_eq (fun i => ?_) (fun i => ?_) (fun i => ?_) n _ ?_
    · exact (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₂ i)
    · exact (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₃ (i + 1) i rfl)
    · exact (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₁ (i + 1) i rfl)
    · rw [← complex_d]
      exact Torsion.d_iCycles_apply _ _ _ _

end Complex

end Checks.HomologySequence
