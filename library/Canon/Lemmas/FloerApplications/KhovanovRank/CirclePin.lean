/-
Lemmas only: the circles of a state with one more variable for the marked circle.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.CircleKernel
import Canon.Lemmas.FloerApplications.KhovanovRank.DeformedCircles

/-!
# The kernel of the circles before pinning

Let `ψ : K[X_s : s ∈ σ] → K[T, X_c : c ∈ C]` be surjective with linear images.  With one more
variable on both sides, kept by the map, the preimage of the relations of the deformed circles is
spanned by a regular sequence of `k` linear and `l` quadratic forms with `k + l + 1 = |σ|`
(`FarFloer.KhovanovRank.exists_regular_unpinned`); the new variable is regular modulo it, and
setting it to zero gives back the preimage under `ψ`
(`FarFloer.KhovanovRank.map_pinMap_unpinnedIdeal`).

## Main declarations

* `FarFloer.KhovanovRank.pinMap`, `FarFloer.KhovanovRank.unpinnedMap`,
  `FarFloer.KhovanovRank.unpinnedIdeal`.
-/

open MvPolynomial Dowlin

namespace FarFloer.KhovanovRank

variable {K : Type*} [Field K] {σ C : Type*}

/-- Setting the new variable to zero. -/
noncomputable def pinMap (K σ : Type*) [Field K] :
    MvPolynomial (Option σ) K →ₐ[K] MvPolynomial σ K :=
  aeval fun a => a.elim 0 X

/-- The old variables come back. -/
@[simp]
theorem pinMap_rename (f : MvPolynomial σ K) : pinMap K σ (rename some f) = f := by
  rw [pinMap, aeval_rename]
  exact aeval_X_left_apply f

/-- Setting the new variable to zero kills its multiples only. -/
theorem pinMap_eq_zero_iff {f : MvPolynomial (Option σ) K} :
    pinMap K σ f = 0 ↔ X none ∣ f := by
  refine ⟨fun h => Ideal.mem_span_singleton.1
    (ker_le_of_congr (pinMap K σ) (rename some) _ (fun a => ?_) h), ?_⟩
  · rcases a with _ | s
    · simp [pinMap]
    · simp [pinMap]
  · rintro ⟨r, rfl⟩
    simp [pinMap]

variable (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial (Option C) K)

/-- The map with one more variable on both sides. -/
noncomputable def unpinnedMap :
    MvPolynomial (Option σ) K →ₐ[K] MvPolynomial (Option (Option C)) K :=
  aeval fun a => a.elim (X none) fun s => rename some (ψ (X s))

/-- The new variable is kept. -/
@[simp]
theorem unpinnedMap_X_none : unpinnedMap ψ (X none) = X none :=
  aeval_X _ _

/-- On the old variables it is the old map. -/
@[simp]
theorem unpinnedMap_rename (f : MvPolynomial σ K) :
    unpinnedMap ψ (rename some f) = rename some (ψ f) := by
  have h : (unpinnedMap ψ).comp (rename some) = (rename some).comp ψ :=
    algHom_ext fun s => by simp [unpinnedMap]
  exact AlgHom.congr_fun h f

/-- The two maps commute with setting the new variable to zero. -/
theorem pinMap_unpinnedMap (f : MvPolynomial (Option σ) K) :
    pinMap K (Option C) (unpinnedMap ψ f) = ψ (pinMap K σ f) := by
  have h : (pinMap K (Option C)).comp (unpinnedMap ψ) = ψ.comp (pinMap K σ) := by
    refine algHom_ext fun a => ?_
    rcases a with _ | s
    · simp [pinMap]
    · rw [show (X (some s) : MvPolynomial (Option σ) K) = rename some (X s) from
          (rename_X _ _).symm,
        AlgHom.comp_apply, AlgHom.comp_apply, unpinnedMap_rename, pinMap_rename, pinMap_rename]
  exact AlgHom.congr_fun h f

/-- The preimage of the relations of the circles before pinning. -/
noncomputable def unpinnedIdeal : Ideal (MvPolynomial (Option σ) K) :=
  ((deformedIdeal K C).map (rename some : _ →ₐ[K] MvPolynomial (Option (Option C)) K)).comap
    (unpinnedMap ψ)

/-- The relations before pinning. -/
theorem map_rename_deformedIdeal :
    (deformedIdeal K C).map (rename some : _ →ₐ[K] MvPolynomial (Option (Option C)) K) =
      Ideal.span (Set.range fun c => X (some (some c)) ^ 2 +
        X (some none) * X (some (some c))) := by
  rw [deformedIdeal, Ideal.map_span, ← Set.range_comp]
  congr 1
  refine congrArg Set.range (funext fun c => ?_)
  simp

/-- **The new variable is regular** modulo the preimage. -/
theorem mem_unpinnedIdeal_of_X_none_mul_mem {f : MvPolynomial (Option σ) K}
    (h : X none * f ∈ unpinnedIdeal ψ) : f ∈ unpinnedIdeal ψ := by
  rw [unpinnedIdeal, Ideal.mem_comap, map_rename_deformedIdeal] at h ⊢
  rw [map_mul, unpinnedMap_X_none] at h
  refine mem_span_of_monic_variable_mul_mem (v := none) (u := 0) (zero_mem _) ?_
    (by simpa [sq, mul_assoc] using Ideal.mul_mem_left _ (X none) h)
  rintro _ ⟨c, rfl⟩
  exact add_mem (pow_mem (X_mem_supported.2 (Option.some_ne_none _)) 2)
    (mul_mem (X_mem_supported.2 (Option.some_ne_none _))
      (X_mem_supported.2 (Option.some_ne_none _)))

/-- **Pinning gives the preimage of the relations.** -/
theorem map_pinMap_unpinnedIdeal :
    (unpinnedIdeal ψ).map (pinMap K σ) = (deformedIdeal K C).comap ψ := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun f hf => ?_) fun f hf => ?_
  · rw [Ideal.mem_comap, Ideal.mem_comap, ← pinMap_unpinnedMap]
    have h := Ideal.mem_map_of_mem (pinMap K (Option C))
      (show unpinnedMap ψ f ∈ (deformedIdeal K C).map _ from hf)
    rwa [Ideal.map_mapₐ, show (pinMap K (Option C)).comp (rename some) = AlgHom.id K _ from
      AlgHom.ext pinMap_rename, Ideal.map_idₐ] at h
  · rw [← pinMap_rename (K := K) f]
    refine Ideal.mem_map_of_mem _ ?_
    rw [unpinnedIdeal, Ideal.mem_comap, unpinnedMap_rename]
    exact Ideal.mem_map_of_mem _ hf

variable [Finite σ] [Finite C] (hψ : ∀ s, (ψ (X s)).IsHomogeneous 1)
  (hsurj : Function.Surjective ψ)

include hψ in
omit [Finite σ] [Finite C] in
/-- The images before pinning are linear. -/
theorem isHomogeneous_unpinnedMap_X (a : Option σ) :
    (unpinnedMap ψ (X a)).IsHomogeneous 1 := by
  rcases a with _ | s
  · rw [unpinnedMap_X_none]
    exact isHomogeneous_X _ _
  · rw [show (X (some s) : MvPolynomial (Option σ) K) = rename some (X s) from (rename_X _ _).symm,
      unpinnedMap_rename]
    exact (hψ s).rename_isHomogeneous

include hsurj in
omit [Finite σ] [Finite C] in
/-- The map before pinning is surjective. -/
theorem unpinnedMap_surjective : Function.Surjective (unpinnedMap ψ) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨MvPolynomial.C r, aeval_C _ r⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ a b⟩
  | mul_X p a hp =>
    obtain ⟨f, rfl⟩ := hp
    rcases a with _ | a
    · exact ⟨f * X none, by simp⟩
    · obtain ⟨g, hg⟩ := hsurj (X a)
      exact ⟨f * rename some g, by simp [hg]⟩

include hψ in
omit [Finite σ] in
/-- A linear form in the preimage is killed. -/
theorem unpinnedMap_eq_zero_of_mem {f : MvPolynomial (Option σ) K} (hf : f.IsHomogeneous 1)
    (hmem : f ∈ unpinnedIdeal ψ) : unpinnedMap ψ f = 0 := by
  have := Fintype.ofFinite C
  rw [unpinnedIdeal, Ideal.mem_comap, map_rename_deformedIdeal] at hmem
  have h2 : ∀ c, (X (some (some c)) ^ 2 + X (some none) * X (some (some c)) :
      MvPolynomial (Option (Option C)) K).IsHomogeneous 2 := fun c =>
    (isHomogeneous_X_pow _ 2).add ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
  by_contra hne
  have hhom := isHomogeneous_map (unpinnedMap ψ) (isHomogeneous_unpinnedMap_X ψ hψ) hf
  have h := mem_span_of_mem_ideal_span (d := 1) (fun g hg => by
    obtain ⟨c, rfl⟩ := hg
    exact ⟨2, one_le_two, h2 c⟩) hhom hmem
  rw [Submodule.span_eq_bot.2, Submodule.mem_bot] at h
  · exact hne h
  · rintro g ⟨⟨c, rfl⟩, hg⟩
    by_contra hg0
    exact absurd ((h2 c).inj_right hg hg0) (by omega)

include hψ hsurj in
/-- **A regular sequence of forms for the preimage.** -/
theorem exists_regular_unpinned :
    ∃ (k l : ℕ) (ell : Fin k → MvPolynomial (Option σ) K)
      (Q : Fin l → MvPolynomial (Option σ) K), k + l + 1 = Nat.card σ ∧
      (∀ e, (ell e).IsHomogeneous 1) ∧ (∀ m, (Q m).IsHomogeneous 2) ∧
      Ideal.span (Set.range (Fin.append ell Q)) = unpinnedIdeal ψ ∧
      ∀ e f, Fin.append ell Q e * f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}) →
        f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}) := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite C
  have hφ := isHomogeneous_unpinnedMap_X ψ hψ
  have hφs := unpinnedMap_surjective ψ hsurj
  set φ := unpinnedMap ψ
  have : FiniteDimensional K ↥(linearKernel φ) := Submodule.finiteDimensional_of_le
    (S₂ := homogeneousSubmodule (Option σ) K 1) inf_le_left
  let b := Module.finBasis K ↥(linearKernel φ)
  have hell : Submodule.span K (Set.range fun e => (b e : MvPolynomial (Option σ) K)) =
      linearKernel φ := by
    rw [show (fun e => (b e : MvPolynomial (Option σ) K)) = (linearKernel φ).subtype ∘ b from rfl,
      Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  let en := (Fintype.equivFin C).symm
  obtain ⟨t, ht, htφ⟩ := exists_linear_lift φ hφ hφs (isHomogeneous_X K (some none))
  choose v hv hvφ using fun c : C =>
    exists_linear_lift φ hφ hφs (isHomogeneous_X K (some (some c)))
  let Q : Fin (Fintype.card C) → MvPolynomial (Option σ) K :=
    fun m => v (en m) ^ 2 + t * v (en m)
  have hQ : ∀ m, φ (Q m) = X (some (some (en m))) ^ 2 +
      (fun _ => X (some none)) m * X (some (some (en m))) := fun m => by
    simp [Q, hvφ, htφ]
  refine ⟨_, _, fun e => (b e : MvPolynomial (Option σ) K), Q, ?_, fun e => (b e).2.1,
    fun m => ((hv _).pow 2).add (ht.mul (hv _)), ?_, fun e f =>
      mem_span_of_append_mul_mem φ hφ hφs hell hQ
        (b.linearIndependent.map' (linearKernel φ).subtype (Submodule.ker_subtype _))
        (fun m m' h => en.injective (Option.some_injective _ (Option.some_injective _ h)))
        (fun _ => X_mem_supported.2 (by simp))⟩
  · have h := finrank_linearKernel φ hφ hφs
    simp only [Fintype.card_option] at h
    rw [Nat.card_eq_fintype_card]
    omega
  · rw [unpinnedIdeal, map_rename_deformedIdeal, ← comap_span_range_eq_span_append φ hφ hφs hell hQ]
    exact congrArg (fun s => (Ideal.span s).comap φ) (en.surjective.range_comp fun c =>
      (X (some (some c)) ^ 2 + X (some none) * X (some (some c)) :
        MvPolynomial (Option (Option C)) K))

end FarFloer.KhovanovRank
