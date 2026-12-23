/-
Borders on a space that is cut into pieces, close to a border on the pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderGlued
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines

/-!
# Borders close to a border on the pieces

Let the places where functions are cut move away, and let borders be given whose vectors and
functions become, up to positive factors, those of a border on the pieces.  Then they frame the
operators that split in the limit, and two such families have the relative sign of the borders on
the pieces.

## Main definition

* `FarFloer.Taubes.AreNear l P W W' f f'`: the borders `f i` become the border `f'` on the pieces.

## Main results

* `FarFloer.Taubes.AreNear.append`: borders written one after the other.
* `FarFloer.Taubes.AreNear.eventually_hasSign`: the signs of the borders.
-/

open Filter Set Topology
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP
open SingularInstanton (Border relSign)

noncomputable section

namespace FarFloer.Taubes

variable {X X' E F E' F' ι : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup X'] [Module ℝ X']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {U : Submodule ℝ X} {U' : Submodule ℝ X'} {l : Filter ι} {P : ι → Pieces E F E' F'}
  {W : WeakSpaces U E F} {W' : WeakSpaces U' E' F'} {f g : ι → Border X X} {f' g' : Border X' X'}

/-- The borders `f i` become the border `f'` on the pieces: up to positive factors, their vectors
are close to those of `f'`, and their functions are so along functions that become pieces. -/
def AreNear (l : Filter ι) (P : ι → Pieces E F E' F') (W : WeakSpaces U E F)
    (W' : WeakSpaces U' E' F') (f : ι → Border X X) (f' : Border X' X') : Prop :=
  ∃ (ψ : ι → Fin f'.m → U) (Q : ι → X → Fin f'.n → ℝ) (a : ι → Fin f'.m → ℝ)
    (b : ι → Fin f'.n → ℝ) (ψ' : Fin f'.m → U'),
    (∀ᶠ i in l, f i = ⟨f'.m, f'.n, fun j => ψ i j, Q i, f'.M⟩) ∧ (∀ j, f'.ψ j = ψ' j) ∧
    (∀ i, IsLinearMap ℝ fun u : U => Q i u) ∧ (∀ i j, 0 < a i j) ∧ (∀ i k, 0 < b i k) ∧
    (∀ i k j, f'.M k j ≠ 0 → b i k * a i j = 1) ∧
    (∀ j, Tendsto (fun i => a i j • W.value (ψ i j) - (P i).glueF (W'.value (ψ' j))) l (𝓝 0)) ∧
    ∀ (u : ι → U) (x : ι → E) (w : U') (z : E'), (∀ᶠ i in l, W.incl (x i) = W.value (u i)) →
      W'.incl z = W'.value w → Tendsto (fun i => x i - (P i).glue z) l (𝓝 0) →
        Tendsto (fun i k => b i k * Q i (u i) k) l (𝓝 (f'.Q w))

namespace AreNear

theorem congr (h : AreNear l P W W' f f') (hfg : ∀ᶠ i in l, f i = g i) :
    AreNear l P W W' g f' := by
  obtain ⟨ψ, Q, a, b, ψ', h1, h2⟩ := h
  exact ⟨ψ, Q, a, b, ψ', (h1.and hfg).mono fun i hi => hi.2.symm.trans hi.1, h2⟩

/-- **Borders written one after the other.** -/
theorem append (hf : AreNear l P W W' f f') (hg : AreNear l P W W' g g') :
    AreNear l P W W' (fun i => (f i).append (g i)) (f'.append g') := by
  obtain ⟨m, n, ψ₀, Q₀, M⟩ := f'
  obtain ⟨m', n', φ₀, R₀, N⟩ := g'
  obtain ⟨ψ, Q, a, b, ψ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf
  obtain ⟨φ, R, c, d, φ', k1, k2, k3, k4, k5, k6, k7, k8⟩ := hg
  refine ⟨fun i => Fin.append (ψ i) (φ i), fun i u => Fin.append (Q i u) (R i u),
    fun i => Fin.append (a i) (c i), fun i => Fin.append (b i) (d i), Fin.append ψ' φ',
    ?_, ?_, fun i => ⟨fun u v => ?_, fun r u => ?_⟩, fun i j => ?_, fun i k => ?_,
    fun i k j h => ?_, fun j => ?_, fun u x w z hx hz hxz => ?_⟩
  · filter_upwards [h1, k1] with i hi ki
    rw [hi, ki]
    refine congrArg (fun v => (⟨_, _, v, _, _⟩ : Border X X)) (funext fun j => ?_)
    refine j.addCases (fun j => ?_) fun j => ?_
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  · refine Fin.addCases (fun j => ?_) fun j => ?_
    · exact (Fin.append_left _ _ j).trans ((h2 j).trans (congrArg _ (Fin.append_left ψ' φ' j).symm))
    · exact (Fin.append_right _ _ j).trans
        ((k2 j).trans (congrArg _ (Fin.append_right ψ' φ' j).symm))
  · exact (congrArg₂ Fin.append ((h3 i).map_add u v) ((k3 i).map_add u v)).trans
      (map_add (FurtherProofs.InstantonKnot.append n n') (Q i u, R i u) (Q i v, R i v))
  · exact (congrArg₂ Fin.append ((h3 i).map_smul r u) ((k3 i).map_smul r u)).trans
      (map_smul (FurtherProofs.InstantonKnot.append n n') r (Q i u, R i u))
  · refine j.addCases (fun j => ?_) fun j => ?_
    · exact (h4 i j).trans_eq (Fin.append_left _ _ j).symm
    · exact (k4 i j).trans_eq (Fin.append_right _ _ j).symm
  · refine k.addCases (fun k => ?_) fun k => ?_
    · exact (h5 i k).trans_eq (Fin.append_left _ _ k).symm
    · exact (k5 i k).trans_eq (Fin.append_right _ _ k).symm
  · revert h
    change (Fin.addCases (motive := fun _ => ℝ) (fun k => Fin.addCases (M k) 0 j)
      (fun k => Fin.addCases 0 (N k) j) k) ≠ 0 → _
    refine k.addCases (fun k => ?_) fun k => ?_ <;> refine j.addCases (fun j => ?_) fun j => ?_ <;>
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
    · exact fun h => h6 i k j fun h' => h ((Fin.addCases_left (motive := fun _ => ℝ) j).trans h')
    · exact fun h => (h (Fin.addCases_right (motive := fun _ => ℝ) j)).elim
    · exact fun h => (h (Fin.addCases_left (motive := fun _ => ℝ) j)).elim
    · exact fun h => k6 i k j fun h' => h ((Fin.addCases_right (motive := fun _ => ℝ) j).trans h')
  · refine j.addCases (fun j => ?_) fun j => ?_
    · simpa only [Fin.append_left] using h7 j
    · simpa only [Fin.append_right] using k7 j
  · have h9 := (h8 u x w z hx hz hxz).prodMk_nhds (k8 u x w z hx hz hxz)
    refine (((FurtherProofs.InstantonKnot.append n n').continuous.tendsto _).comp h9).congr
      fun i => funext fun k => ?_
    refine k.addCases (fun k => ?_) fun k => ?_
    · simp [append_apply]
    · simp [append_apply]

/-- Operators with the same corner are comparable. -/
private theorem sub_mem_of_corner_eq {m n : ℕ} {R S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}
    (h : corner S = corner R) : S - R ∈ approximable (E × (Fin m → ℝ)) (F × (Fin n → ℝ)) := by
  refine mem_approximable_prod (mem_approximable_coprod ?_
    (mem_approximable_of_finiteDimensional _ (.inl inferInstance)))
    (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  convert zero_mem (approximable E F)
  exact sub_eq_zero.2 h

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] {D : ι → X → X}
  {L : ι → E →L[ℝ] F} {D' : X' → X'} {L' : E' →L[ℝ] F'}

/-- **Near borders are read** by operators with the sign of the glued operator. -/
theorem eventually_exists_reads (h : AreNear l P W W' f f') (hP : IsExhausting l P)
    (hL : IsSplitting l P L L') (hD : ∀ᶠ i in l, W.Realises (D i) (L i)) (hD' : W'.Realises D' L')
    {S : E' × (Fin f'.m → ℝ) →L[ℝ] F' × (Fin f'.n → ℝ)} (hS : W'.Reads L' f'.ψ f'.Q f'.M S) :
    ∀ᶠ i in l, ∃ R : E × (Fin (f i).m → ℝ) →L[ℝ] F × (Fin (f i).n → ℝ),
      W.Reads (L i) (f i).ψ (f i).Q (f i).M R ∧ sign ((P i).glued (L i) S) R = 1 := by
  obtain ⟨ψ, Q, a, b, ψ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨A, hA, hA'⟩ := hS.exists_lastMap
  have hc := hS.toHasVectors.corner_eq
  obtain ⟨ε, hε, h9⟩ := hP.exists_isInvertible_glued hS.isInvertible
  have h10 := WeakSpaces.eventually_exists_reads (M := fun _ => f'.M) hP (L := L) (S := S)
    (hc.symm ▸ hL) hS.isInvertible (W := fun _ => W) hD h3 h4 h5 (fun i j => (ψ i j).2)
    (fun j => ?_) hA fun y u x p hx hxz hp => ?_
  · filter_upwards [h1, h9, h10, hL ε hε] with i hi h9 h10 hLi
    rw [hi]
    obtain ⟨R, hR, hR'⟩ := h10
    refine ⟨R, hR, ?_⟩
    rw [sign_eq_relSign (h9 _ (hc.symm ▸ hLi)) hR.isInvertible (sub_mem_of_corner_eq
      (hR.toHasVectors.corner_eq.trans Pieces.corner_glued.symm)), hR']
  · have h11 : (S (0, Pi.single j 1)).1 = W'.value (ψ' j) := by
      rw [hS.fst_eq, map_zero, zero_add, Finset.sum_eq_single j (fun k _ hk => by
        rw [Pi.single_eq_of_ne hk, zero_smul]) (fun h => (h (Finset.mem_univ j)).elim),
        Pi.single_eq_same, one_smul]
      exact congrArg W'.value (Subtype.ext (h2 j))
    rw [h11]
    exact h7 j
  · have h11 : S (S.inverse (0, y)) = (0, y) := hS.isInvertible.self_apply_inverse (0, y)
    obtain ⟨w, hw, -⟩ := hS.toHasVectors.exists_good hD' (x := (S.inverse (0, y)).1)
      (p := (S.inverse (0, y)).2) (f := 0) ((congrArg Prod.fst h11).trans (map_zero _).symm)
    rw [← hA' _ w y hw h11]
    refine ((h8 u x w _ (hx.mono fun i hi => hi.1) hw hxz).add
      ((Continuous.matrix_mulVec (A := fun _ => f'.M) continuous_const continuous_id).tendsto _
        |>.comp hp)).congr fun i => funext fun k => ?_
    refine (congrArg (b i k * Q i (u i) k + ·) ?_).trans (mul_add (b i k) _ _).symm
    change ∑ j, f'.M k j * p i j = b i k * ∑ j, f'.M k j * (a i j * p i j)
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (Finset.mul_sum _ _ (b i k)).symm
    by_cases h12 : f'.M k j = 0
    · rw [h12, zero_mul, zero_mul, mul_zero]
    · linear_combination -(f'.M k j * p i j) * h6 i k j h12

variable {f₁ f₂ : ι → Border X X} {f₁' f₂' : Border X' X'} {D₁ D₂ : ι → X → X}
  {L₁ L₂ : ι → E →L[ℝ] F} {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} {Q₀ : Set (X' → ℝ)}

/-- **The signs of near borders** differ like the borders on the pieces. -/
theorem eventually_hasSign [CompleteSpace F'] (h₁ : AreNear l P W W' f₁ f₁')
    (h₂ : AreNear l P W W' f₂ f₂') (hP : IsExhausting l P) (hL₁ : IsSplitting l P L₁ L')
    (hL₂ : IsSplitting l P L₂ L') (hD₁ : ∀ᶠ i in l, W.Realises (D₁ i) (L₁ i))
    (hD₂ : ∀ᶠ i in l, W.Realises (D₂ i) (L₂ i)) (hσ : Orients 𝒟 σ) (h𝒟 : IsOperatorClass 𝒟)
    (h𝒟₁ : ∀ᶠ i in l, L₁ i ∈ 𝒟) (h𝒟₂ : ∀ᶠ i in l, L₂ i ∈ 𝒟) (hD' : W'.Realises D' L')
    (hL' : L'.IsFredholm) (hf₁ : f₁'.IsFraming D' U' U' Q₀) (hf₂ : f₂'.IsFraming D' U' U' Q₀) :
    ∀ᶠ i in l, ∃ s, s * s = 1 ∧ W.HasSign (L₁ i) σ (f₁ i) s ∧
      W.HasSign (L₂ i) σ (f₂ i) (s * relSign D' U' U' Q₀ f₁' f₂') := by
  obtain ⟨-, S₁, hS₁, -⟩ := hD'.exists_hasSign hL' hf₁ ⟨fun _ => 0⟩
  obtain ⟨-, S₂, hS₂, -⟩ := hD'.exists_hasSign hL' hf₂ ⟨fun _ => 0⟩
  have e₁ := hS₁.toHasVectors.corner_eq
  have e₂ := hS₂.toHasVectors.corner_eq
  obtain ⟨ε, hε, h3⟩ := hP.exists_sign_glued_eq hS₁.isInvertible hS₂.isInvertible
    (by rw [e₁, e₂, sub_self]; exact zero_mem _)
  obtain ⟨ε₁, hε₁, i₁⟩ := hP.exists_isInvertible_glued hS₁.isInvertible
  obtain ⟨ε₂, hε₂, i₂⟩ := hP.exists_isInvertible_glued hS₂.isInvertible
  rw [e₁] at i₁
  rw [e₂] at i₂
  rw [e₁, e₂] at h3
  filter_upwards [h₁.eventually_exists_reads hP hL₁ hD₁ hD' hS₁,
    h₂.eventually_exists_reads hP hL₂ hD₂ hD' hS₂, h3, i₁, i₂, hL₁ _ (lt_min hε hε₁),
    hL₂ _ (lt_min hε hε₂), h𝒟₁, h𝒟₂] with i ⟨R₁, hR₁, k₁⟩ ⟨R₂, hR₂, k₂⟩ h3 i₁ i₂ l₁ l₂ m₁ m₂
  have j₁ := i₁ _ (l₁.mono (min_le_right _ _))
  have j₂ := i₂ _ (l₂.mono (min_le_right _ _))
  have c₁ : corner ((P i).glued (L₁ i) S₁) ∈ 𝒟 := by rwa [Pieces.corner_glued]
  have c₂ : corner ((P i).glued (L₂ i) S₂) ∈ 𝒟 := by rwa [Pieces.corner_glued]
  have n₁ : σ R₁ = σ ((P i).glued (L₁ i) S₁) := by
    rw [hσ.eq_mul_sign c₁ (hR₁.toHasVectors.corner_eq ▸ m₁) j₁ hR₁.isInvertible, k₁, mul_one]
  have n₂ : σ R₂ = σ ((P i).glued (L₂ i) S₂) := by
    rw [hσ.eq_mul_sign c₂ (hR₂.toHasVectors.corner_eq ▸ m₂) j₂ hR₂.isInvertible, k₂, mul_one]
  refine ⟨_, hσ.mul_self (hR₁.toHasVectors.corner_eq ▸ m₁) hR₁.isInvertible, ⟨R₁, hR₁, rfl⟩,
    R₂, hR₂, ?_⟩
  rw [hS₁.relSign_eq hD' hL' hf₁ hf₂ hS₂, n₁, n₂, hσ.eq_mul_sign c₁ c₂ j₁ j₂,
    h3 _ _ (l₁.mono (min_le_left _ _)) (l₂.mono (min_le_left _ _)) (h𝒟.sub_mem m₁ m₂)]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The sign of a border is unique. -/
theorem _root_.FurtherProofs.InstantonKnot.WeakSpaces.HasSign.unique {L : E →L[ℝ] F} {D : X → X}
    {f : Border X X} {s s' : ℤ} (h : W.HasSign L σ f s) (h' : W.HasSign L σ f s')
    (hD : W.Realises D L) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟) : s = s' := by
  obtain ⟨R, hR, rfl⟩ := h
  obtain ⟨R', hR', rfl⟩ := h'
  have e := hR.toHasVectors.corner_eq
  have e' := hR'.toHasVectors.corner_eq
  rw [hσ.eq_mul_sign (e ▸ hL) (e' ▸ hL) hR.isInvertible hR'.isInvertible,
    sign_eq_relSign hR.isInvertible hR'.isInvertible (sub_mem_of_corner_eq (e'.trans e.symm)),
    hR.relSign_eq_one hD hR', mul_one]

end AreNear

end FarFloer.Taubes
