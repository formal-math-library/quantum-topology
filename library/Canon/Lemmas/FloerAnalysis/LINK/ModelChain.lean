/-
Models with one variable on every component, carried along stabilisations and moves.
-/
import Canon.FloerAnalysis.FilteredHomotopy
import Canon.Lemmas.FloerAnalysis.LINK.FreeStabilisationAlgebra
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence

/-!
# Models of the complexes of diagrams with several pairs of basepoints

A diagram with one pair on every component of a link gives a complex over `F₂[U_1, …, U_r]`; a
diagram with `k` pairs one over `F₂[U_1, …, U_k]`, regarded over the smaller ring through a choice
`u` of one pair on every component.  The first is a model of the second when they are
quasi-isomorphic as filtered complexes after a shift of the two gradings.  Models are carried
along free stabilisations, filtered homotopy equivalences up to shifts and renumberings
(Manolescu, Ozsváth and Sarkar, Sections 2 and 3).

## Main definitions

* `FloerAnalysis.Link.IsModel`: the relation.

## Main results

* `Grid.FilteredQuasiIsomorphicAlong.shift`, `Grid.FilteredQuasiIsomorphicAlong.reindex`,
  `Grid.FilteredQuasiIsomorphicAlong.comp_renaming`: operations on roofs.
* `FloerAnalysis.Link.IsModel.refl`, `FloerAnalysis.Link.IsModel.freeStabilised`,
  `FloerAnalysis.Link.IsModel.of_homotopyEquivalent`, `FloerAnalysis.Link.IsModel.renumber`: the
  steps.
-/

noncomputable section

universe u v w w'

namespace Grid

section Roof

variable {k : Type u} [CommRing k] {σ τ τ' : Type w} {ι : Type w'} {A B : Type v}
  [AddCommGroup A] [AddCommGroup B] [Module (MvPolynomial τ k) A] [Module (MvPolynomial τ' k) B]
  {g : σ → ι → ℚ} {u : σ → τ} {u' : σ → τ'} {gradeA : ℤ → AddSubgroup A}
  {levelA : (ι → ℚ) → Submodule (MvPolynomial τ k) A} {dA : A →ₗ[MvPolynomial τ k] A}
  {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule (MvPolynomial τ' k) B}
  {dB : B →ₗ[MvPolynomial τ' k] B}

/-- A comparison stays one when both sides are shifted alike. -/
theorem FilteredQuasiIsomorphicAlong.shift
    (h : FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB) (a : ℤ)
    (b : ι → ℚ) :
    FilteredQuasiIsomorphicAlong g u u' (fun e => gradeA (e + a)) (fun s => levelA (s + b)) dA
      (fun e => gradeB (e + a)) (fun s => levelB (s + b)) dB := by
  obtain ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  exact ⟨C, i1, i2, _, _, dC, hC.shift a b,
    ⟨φ, fun e c hc => hφ.1 _ c hc, fun s c hc => hφ.2.1 _ c hc, hφ.2.2.1,
      fun s => hφ.2.2.2 (s + b)⟩,
    ψ, fun e c hc => hψ.1 _ c hc, fun s c hc => hψ.2.1 _ c hc, hψ.2.2.1,
      fun s => hψ.2.2.2 (s + b)⟩

/-- A comparison stays one when the levels are indexed along a bijection of the coordinates. -/
theorem FilteredQuasiIsomorphicAlong.reindex {ι' : Type w'}
    (h : FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB) (c : ι ≃ ι')
    {g' : σ → ι' → ℚ} (hg : ∀ i j, g' i (c j) = g i j) :
    FilteredQuasiIsomorphicAlong g' u u' gradeA (fun s => levelA fun j => s (c j)) dA
      gradeB (fun s => levelB fun j => s (c j)) dB := by
  obtain ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  refine ⟨C, i1, i2, gradeC, fun s => levelC fun j => s (c j), dC,
    { weight_nonneg := fun i j' => ?_
      grade_isInternal := hC.grade_isInternal
      C_smul_mem_grade := hC.C_smul_mem_grade
      X_smul_mem_grade := hC.X_smul_mem_grade
      level_mono := fun s t hst => hC.level_mono _ _ fun j => hst (c j)
      X_smul_mem_level := fun i s m hm => ?_
      exists_level_eq_top := ?_
      level_le_iSup_inf_grade := fun s => hC.level_le_iSup_inf_grade _
      d_mem_level := fun s => hC.d_mem_level _
      d_mem_grade := hC.d_mem_grade
      d_comp_d := hC.d_comp_d },
    ⟨φ, hφ.1, fun s => hφ.2.1 _, hφ.2.2.1, fun s => hφ.2.2.2 _⟩,
    ψ, hψ.1, fun s => hψ.2.1 _, hψ.2.2.1, fun s => hψ.2.2.2 _⟩
  · rw [← c.apply_symm_apply j', Pi.zero_apply, hg]
    exact hC.weight_nonneg i _
  · have h1 := hC.X_smul_mem_level i _ m hm
    rwa [show (fun j => (s - g' i : ι' → ℚ) (c j)) = (fun j => s (c j)) - g i from
      funext fun j => by simp [hg]]
  · obtain ⟨s₀, hs₀⟩ := hC.exists_level_eq_top
    exact ⟨fun j' => s₀ (c.symm j'), fun s hs => hs₀ _ fun j => by simpa using hs (c j)⟩

/-- A comparison over `k[σ]` gives one over `k[σ']` for every renaming `v : σ' → σ`. -/
theorem FilteredQuasiIsomorphicAlong.comp_renaming {σ' : Type w}
    (h : FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB) (v : σ' → σ)
    {g' : σ' → ι → ℚ} (hg : ∀ i, g (v i) = g' i) :
    FilteredQuasiIsomorphicAlong g' (u ∘ v) (u' ∘ v) gradeA levelA dA gradeB levelB dB := by
  obtain ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  exact ⟨Renamed v C, inferInstance, inferInstance, gradeC,
    fun s => Renamed.level k v (levelC s), Renamed.map k v dC, hC.renamed hg,
    ⟨{ toFun := fun c => φ (Renamed.out k v c)
       map_add' := fun c c' => φ.map_add (Renamed.out k v c) (Renamed.out k v c')
       map_smul' := fun p c => (φ.map_smulₛₗ (MvPolynomial.rename v p) (Renamed.out k v c)).trans
        (congrArg (· • φ (Renamed.out k v c)) (MvPolynomial.rename_rename v u p)) }, hφ⟩,
    { toFun := fun c => ψ (Renamed.out k v c)
      map_add' := fun c c' => ψ.map_add (Renamed.out k v c) (Renamed.out k v c')
      map_smul' := fun p c => (ψ.map_smulₛₗ (MvPolynomial.rename v p) (Renamed.out k v c)).trans
        (congrArg (· • ψ (Renamed.out k v c)) (MvPolynomial.rename_rename v u' p)) }, hψ⟩

end Roof

end Grid

namespace FloerAnalysis.Link

open HeegaardFloer MvPolynomial
open FloerAnalysis.MinusLaws (mem_maslovPiece_iff mem_alexanderLevel_iff)

variable {Γ G G' : Type} {r k : ℕ}

/-- The complex `δ₀` with one variable on every component is a model of the complex `δ` with `k`
variables, the variable of the component `i` acting as that of the pair `u i`. -/
def IsModel (M₀ : Γ → ℤ) (A₀ : Γ → Fin r → ℚ)
    (δ₀ : (Γ →₀ MvPolynomial (Fin r) (ZMod 2)) →ₗ[MvPolynomial (Fin r) (ZMod 2)]
      (Γ →₀ MvPolynomial (Fin r) (ZMod 2)))
    (comp : Fin k → Fin r) (u : Fin r → Fin k) (M : G → ℤ) (A : G → Fin r → ℚ)
    (δ : (G →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (G →₀ MvPolynomial (Fin k) (ZMod 2))) : Prop :=
  (∀ i, comp (u i) = i) ∧
    Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ ∧
    ∃ (a : ℤ) (b : Fin r → ℚ), Grid.FilteredQuasiIsomorphicAlong
      (fun i : Fin r => Pi.single i (1 : ℚ)) id u (maslovPiece M₀) (alexanderLevel id A₀) δ₀
      (maslovPiece fun x => M x - a) (alexanderLevel comp fun x => A x - b) δ

variable {M₀ : Γ → ℤ} {A₀ : Γ → Fin r → ℚ}
  {δ₀ : (Γ →₀ MvPolynomial (Fin r) (ZMod 2)) →ₗ[MvPolynomial (Fin r) (ZMod 2)]
    (Γ →₀ MvPolynomial (Fin r) (ZMod 2))}
  {comp : Fin k → Fin r} {u : Fin r → Fin k} {M : G → ℤ} {A : G → Fin r → ℚ}
  {δ : (G →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
    (G →₀ MvPolynomial (Fin k) (ZMod 2))}

/-- A filtered complex is a model of itself. -/
theorem IsModel.refl (h : Grid.IsFilteredComplex (fun i : Fin r => Pi.single i (1 : ℚ))
      (maslovPiece M₀) (alexanderLevel id A₀) δ₀) :
    IsModel M₀ A₀ δ₀ id id M₀ A₀ δ₀ := by
  refine ⟨fun _ => rfl, h, 0, 0, ?_⟩
  rw [show (fun x => M₀ x - 0) = M₀ from funext fun x => sub_zero _,
    show (fun x => A₀ x - 0) = A₀ from funext fun x => sub_zero _]
  exact Grid.filteredQuasiIsomorphicAlong_id_iff.2 (Grid.FilteredQuasiIsomorphic.refl h)

/-- A comparison of two complexes of diagrams stays one when both are shifted alike. -/
theorem filteredQuasiIsomorphicAlong_shift {k' m : ℕ} {g : Fin m → Fin r → ℚ} {w : Fin m → Fin k}
    {comp' : Fin k' → Fin r} {M' : G' → ℤ} {A' : G' → Fin r → ℚ}
    {δ' : (G' →₀ MvPolynomial (Fin k') (ZMod 2)) →ₗ[MvPolynomial (Fin k') (ZMod 2)]
      (G' →₀ MvPolynomial (Fin k') (ZMod 2))} {v : Fin m → Fin k'}
    (h : Grid.FilteredQuasiIsomorphicAlong g w v
      (maslovPiece M) (alexanderLevel comp A) δ (maslovPiece M') (alexanderLevel comp' A') δ')
    (a : ℤ) (b : Fin r → ℚ) :
    Grid.FilteredQuasiIsomorphicAlong g w v
      (maslovPiece fun x => M x - a) (alexanderLevel comp fun x => A x - b) δ
      (maslovPiece fun x => M' x - a) (alexanderLevel comp' fun x => A' x - b) δ' := by
  have h1 := h.shift a b
  rwa [← funext (maslovPiece_shift (M := M) a), ← funext (maslovPiece_shift (M := M') a),
    ← funext (alexanderLevel_shift (comp := comp) (A := A) b),
    ← funext (alexanderLevel_shift (comp := comp') (A := A') b)] at h1

/-- A model is carried along a comparison up to shifts. -/
theorem IsModel.trans_along [Finite G] {k' : ℕ} {comp' : Fin k' → Fin r} {u' : Fin r → Fin k'}
    {M' : G' → ℤ} {A' : G' → Fin r → ℚ}
    {δ' : (G' →₀ MvPolynomial (Fin k') (ZMod 2)) →ₗ[MvPolynomial (Fin k') (ZMod 2)]
      (G' →₀ MvPolynomial (Fin k') (ZMod 2))}
    (hm : IsModel M₀ A₀ δ₀ comp u M A δ) (hu' : ∀ i, comp' (u' i) = i)
    (hC : Grid.IsFilteredComplex (fun i : Fin k' => Pi.single (comp' i) (1 : ℚ)) (maslovPiece M')
      (alexanderLevel comp' A') δ')
    {a' : ℤ} {b' : Fin r → ℚ}
    (h : Grid.FilteredQuasiIsomorphicAlong (fun i : Fin r => Pi.single i (1 : ℚ)) u u'
      (maslovPiece M) (alexanderLevel comp A) δ
      (maslovPiece fun x => M' x - a') (alexanderLevel comp' fun x => A' x - b') δ') :
    IsModel M₀ A₀ δ₀ comp' u' M' A' δ' := by
  obtain ⟨hu, hB, a, b, h₁⟩ := hm
  have h₂ := filteredQuasiIsomorphicAlong_shift h a b
  rw [show (fun x => M' x - a' - a) = fun x => M' x - (a' + a) from funext fun x => by ring,
    show (fun x => A' x - b' - b) = fun x => A' x - (b' + b) from funext fun x => by abel] at h₂
  exact ⟨hu', hC, a' + a, b' + b, Grid.FilteredQuasiIsomorphicAlong.trans
    (g' := fun i => Pi.single (comp i) 1) (fun i => by rw [hu i])
    (isFilteredComplex_shift hB a b) h₁ h₂⟩

/-- **A free stabilisation** carries a model to the stabilised complex. -/
theorem IsModel.freeStabilised [Fintype G] [Fintype G'] {comp' : Fin (k + 1) → Fin r}
    {e : G × Bool ≃ G'} {ρ : G → ℕ} {M' : G' → ℤ} {A' : G' → Fin r → ℚ}
    {δ' : (G' →₀ MvPolynomial (Fin (k + 1)) (ZMod 2)) →ₗ[MvPolynomial (Fin (k + 1)) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin (k + 1)) (ZMod 2))}
    (hm : IsModel M₀ A₀ δ₀ comp u M A δ) (hcomp : ∀ i, comp' i.castSucc = comp i)
    (h : IsFreeStabilised e ρ δ δ')
    (hM : ∀ x, M' (e (x, true)) = M x) (hM' : ∀ x, M' (e (x, false)) = M' (e (x, true)) - 1)
    (hA : ∀ x, A' (e (x, true)) = A x)
    (hA' : ∀ x j, A' (e (x, false)) j ≤
      A' (e (x, true)) j - if comp' (Fin.last k) = j then 1 else 0)
    (hC : Grid.IsFilteredComplex (fun i => Pi.single (comp' i) (1 : ℚ)) (maslovPiece M')
      (alexanderLevel comp' A') δ') :
    IsModel M₀ A₀ δ₀ comp' (Fin.castSucc ∘ u) M' A' δ' := by
  obtain rfl : (fun i : Fin k => comp' i.castSucc) = comp := funext hcomp
  have h₁ := (filteredQuasiIsomorphicAlong_freeStabilised h hM hM' hA hA' hC).comp_renaming u
    (g' := fun i : Fin r => Pi.single i (1 : ℚ))
    fun i => congrArg (fun j => Pi.single j (1 : ℚ)) (hm.1 i)
  refine hm.trans_along (fun i => hm.1 i) hC (a' := 0) (b' := 0) ?_
  rw [show (fun x => M' x - 0) = M' from funext fun x => sub_zero _,
    show (fun x => A' x - 0) = A' from funext fun x => sub_zero _]
  exact h₁

/-- **A filtered homotopy equivalence up to shifts** carries a model. -/
theorem IsModel.of_homotopyEquivalent [Finite G] [Finite G'] {M' : G' → ℤ}
    {A' : G' → Fin r → ℚ}
    {δ' : (G' →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin k) (ZMod 2))}
    (hm : IsModel M₀ A₀ δ₀ comp u M A δ) {a' : ℤ} {b' : Fin r → ℚ}
    (h : FilteredHomotopyEquivalent (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ (maslovPiece fun x => M' x - a')
      (alexanderLevel comp fun x => A' x - b') δ') :
    IsModel M₀ A₀ δ₀ comp u M' A' δ' := by
  obtain ⟨hX, hY, φ, ψ, H, H', f1, -, -, -, f2, g2, u2, v2, hφ, hψ, hH, hH'⟩ := h
  have hY' := isFilteredComplex_shift hY (-a') (-b')
  rw [show (fun x => M' x - a' - -a') = M' from funext fun x => by ring,
    show (fun x => A' x - b' - -b') = A' from funext fun x => by abel] at hY'
  refine hm.trans_along hm.1 hY' (a' := a') (b' := b') ?_
  refine (Grid.filteredQuasiIsomorphicAlong_id_iff.2
    (Grid.filteredQuasiIsomorphic_of_homotopyEquiv hX φ ψ H H' f1 f2
      (LinearMap.congr_fun hφ) g2 (LinearMap.congr_fun hψ) u2 v2 (LinearMap.congr_fun hH)
      (LinearMap.congr_fun hH'))).comp_renaming u fun i => by rw [hm.1 i]

/-- The relabelling of generators and variables. -/
def renumbering (e : G ≃ G') {k' : ℕ} (σ : Fin k ≃ Fin k') :
    (G →₀ MvPolynomial (Fin k) (ZMod 2)) ≃+ (G' →₀ MvPolynomial (Fin k') (ZMod 2)) :=
  (Finsupp.mapRange.addEquiv (renameEquiv (ZMod 2) σ).toAddEquiv).trans
    (Finsupp.domCongr e)

/-- The relabelling, entry by entry. -/
theorem renumbering_apply (e : G ≃ G') {k' : ℕ} (σ : Fin k ≃ Fin k')
    (c : G →₀ MvPolynomial (Fin k) (ZMod 2)) (x : G) :
    renumbering e σ c (e x) = rename σ (c x) := by
  simp [renumbering, Finsupp.equivMapDomain_apply]

/-- **A renumbering** of the generators and of the pairs carries a model. -/
theorem IsModel.renumber [Fintype G] [Fintype G'] {k' : ℕ} {comp' : Fin k' → Fin r}
    {M' : G' → ℤ} {A' : G' → Fin r → ℚ}
    {δ' : (G' →₀ MvPolynomial (Fin k') (ZMod 2)) →ₗ[MvPolynomial (Fin k') (ZMod 2)]
      (G' →₀ MvPolynomial (Fin k') (ZMod 2))}
    (hm : IsModel M₀ A₀ δ₀ comp u M A δ) (e : G ≃ G') (σ : Fin k ≃ Fin k')
    (hcomp : ∀ i, comp' (σ i) = comp i) (hM : ∀ x, M' (e x) = M x) (hA : ∀ x, A' (e x) = A x)
    (hδ : ∀ x y, δ' (Finsupp.single (e x) 1) (e y) = rename σ (δ (Finsupp.single x 1) y)) :
    IsModel M₀ A₀ δ₀ comp' (σ ∘ u) M' A' δ' := by
  classical
  set Φ := renumbering e σ with hΦ
  have hsmul : ∀ (p : MvPolynomial (Fin k) (ZMod 2)) c, Φ (p • c) = rename σ p • Φ c := fun p c => by
    ext y : 1
    obtain ⟨x, rfl⟩ := e.surjective y
    simp [hΦ, renumbering_apply]
  have hd : ∀ c, Φ (δ c) = δ' (Φ c) := fun c => by
    ext y : 1
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [map_apply_eq_sum δ', ← e.sum_comp, hΦ, renumbering_apply, map_apply_eq_sum δ, map_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [renumbering_apply, hδ, map_mul]
  have hmon : ∀ c (P : G' → (Fin k' →₀ ℕ) → Prop),
      (∀ y, ∀ m ∈ (Φ c y).support, P y m) ↔
        ∀ x, ∀ m ∈ (c x).support, P (e x) (Finsupp.mapDomain σ m) := by
    intro c P
    refine ⟨fun h x m hm => h (e x) _ ?_, fun h y m hm => ?_⟩
    · rw [hΦ, renumbering_apply, mem_support_iff, coeff_rename_mapDomain _ σ.injective]
      exact mem_support_iff.1 hm
    · obtain ⟨x, rfl⟩ := e.surjective y
      rw [hΦ, renumbering_apply, mem_support_iff] at hm
      obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
      exact h x m₀ (mem_support_iff.2 h₀)
  have hgrade : ∀ d c, Φ c ∈ maslovPiece M' d ↔ c ∈ maslovPiece M d := fun d c => by
    rw [mem_maslovPiece_iff, mem_maslovPiece_iff, hmon c fun y m => M' y - 2 * ∑ i, (m i : ℤ) = d]
    simp [← σ.sum_comp, hM]
  have hlevel : ∀ s c, Φ c ∈ alexanderLevel comp' A' s ↔ c ∈ alexanderLevel comp A s :=
    fun s c => by
    rw [mem_alexanderLevel_iff, mem_alexanderLevel_iff, hmon c fun y m => ∀ j, A' y j -
      ∑ i ∈ Finset.univ.filter (fun i => comp' i = j), (m i : ℚ) ≤ s j]
    simp [Finset.sum_filter, ← σ.sum_comp, hA, hcomp]
  obtain ⟨hu, hB, -⟩ := id hm
  have hC : Grid.IsFilteredComplex (fun i : Fin k' => Pi.single (comp' i) (1 : ℚ))
      (maslovPiece M') (alexanderLevel comp' A') δ' := by
    refine MinusLaws.isFilteredComplex M' comp' A' δ' (fun x y m hm' => ?_)
      (fun x y m hm' j => ?_) (LinearMap.ext fun c => ?_)
    · have hx : (Finsupp.single x 1 : G' →₀ MvPolynomial (Fin k') (ZMod 2)) ∈
          maslovPiece M' (M' x) := single_mem_maslovPiece x
      obtain ⟨c, hc⟩ := Φ.surjective (Finsupp.single x 1)
      rw [← hc] at hx hm'
      rw [← hd] at hm'
      exact mem_maslovPiece_iff.1 ((hgrade _ _).2 (hB.d_mem_grade _ _ ((hgrade _ _).1 hx))) y m hm'
    · have hx : (Finsupp.single x 1 : G' →₀ MvPolynomial (Fin k') (ZMod 2)) ∈
          alexanderLevel comp' A' (A' x) := single_mem_alexanderLevel x
      obtain ⟨c, hc⟩ := Φ.surjective (Finsupp.single x 1)
      rw [← hc] at hx hm'
      rw [← hd] at hm'
      exact mem_alexanderLevel_iff.1 ((hlevel _ _).2 (hB.d_mem_level _ _ ((hlevel _ _).1 hx)))
        y m hm' j
    · obtain ⟨c, rfl⟩ := Φ.surjective c
      rw [LinearMap.comp_apply, ← hd, ← hd, LinearMap.zero_apply,
        show δ (δ c) = 0 from LinearMap.congr_fun hB.d_comp_d c, map_zero]
  have h₁ : Grid.FilteredQuasiIsomorphicAlong (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) id σ
      (maslovPiece M) (alexanderLevel comp A) δ (maslovPiece M') (alexanderLevel comp' A') δ' := by
    refine Grid.FilteredQuasiIsomorphicAlong.of_map hB (fun _ => rfl) Φ.toAddMonoidHom
      (fun p c => ?_) (fun d c hc => (hgrade d c).2 hc) (fun s c hc => (hlevel s c).2 hc) hd
      (fun s c _ _ ⟨b, hb, hdb⟩ => ⟨Φ.symm b, ?_, ?_⟩) fun s b hb hdb =>
        ⟨Φ.symm b, ?_, ?_, 0, zero_mem _, by simp⟩
    · simp [hsmul]
    · rwa [← hlevel, Φ.apply_symm_apply]
    · exact Φ.injective (by rw [hd, Φ.apply_symm_apply]; exact hdb)
    · rwa [← hlevel, Φ.apply_symm_apply]
    · exact Φ.injective (by rw [hd, Φ.apply_symm_apply, hdb, map_zero])
  refine hm.trans_along (fun i => by rw [Function.comp_apply, hcomp, hu]) hC
    (a' := 0) (b' := 0) ?_
  rw [show (fun x => M' x - 0) = M' from funext fun x => sub_zero _,
    show (fun x => A' x - 0) = A' from funext fun x => sub_zero _]
  exact h₁.comp_renaming u fun i => by rw [hu i]

end FloerAnalysis.Link
