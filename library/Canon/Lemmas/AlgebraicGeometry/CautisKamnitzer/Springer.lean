/-
The two-block Springer fibre inside the scheme of chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ModelMaps

/-!
# The Springer fibre

The chains of length `2m` in `A^{2m}` are the chains in `A^{2N}` whose last member is `ker z^m`;
they form a closed subscheme.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme Submodule

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CautisKamnitzer

namespace Chain

variable {A : Type} [CommRing A] {N n m : ℕ}

theorem space_le_last (L : Chain A N n) (i : Fin (n + 1)) : L.space i ≤ L.space (Fin.last n) :=
  Fin.monotone_iff_le_succ.2 L.le_succ (Fin.le_last i)

/-- A member of full rank is everything. -/
theorem space_last_eq_top (L : Chain A m (2 * m)) : L.space (Fin.last (2 * m)) = ⊤ := by
  have := L.finite_quotient (Fin.last (2 * m))
  have := L.projective_quotient (Fin.last (2 * m))
  have h : Function.Injective (0 : ((Fin 2 × Fin m → A) ⧸ L.space (Fin.last (2 * m)))
    →ₗ[A] PUnit.{1}) :=
    Module.injective_of_surjective_of_rankAtStalk_eq _ (fun y => ⟨0, Subsingleton.elim _ _⟩)
      fun q => by
        have h1 := L.rankAtStalk_quotient (Fin.last (2 * m)) q
        rw [Module.rankAtStalk_eq_zero_of_subsingleton (R := A) (M := PUnit.{1})]
        simp only [Fin.val_last] at h1
        simp only [Pi.zero_apply]
        omega
  rw [eq_top_iff]
  exact fun v _ => (Quotient.mk_eq_zero _).1 (h rfl)

theorem space_last_extend (h : m ≤ N) (L : Chain A m (2 * m)) :
    (L.extend h).space (Fin.last (2 * m)) = LinearMap.ker (shift A N ^ m) := by
  show (L.space (Fin.last (2 * m))).map (coordExtend A m N) = _
  rw [L.space_last_eq_top, Submodule.map_top, range_coordExtend h]

theorem exists_extend_eq_of_space_last (h : m ≤ N) (L : Chain A N n)
    (hL : L.space (Fin.last n) = LinearMap.ker (shift A N ^ m)) :
    ∃ L₀ : Chain A m n, L₀.extend h = L :=
  L.exists_extend_eq h fun i => (L.space_le_last i).trans hL.le

end Chain

variable {N m : ℕ}

/-- The kernel of `z^m` on `ℂ^{2N}` is a copy of `ℂ^{2m}` with its `z`. -/
theorem exists_linearEquiv_ker_shift_pow (h : m ≤ N) :
    ∃ e : (Fin 2 × Fin m → ℂ) ≃ₗ[ℂ] LinearMap.ker (shift ℂ N ^ m),
      ∀ v, (e (shift ℂ m v) : Fin 2 × Fin N → ℂ) = shift ℂ N (e v) :=
  ⟨(LinearEquiv.ofInjective (coordExtend ℂ m N) (coordExtend_injective h)).trans
    (LinearEquiv.ofEq _ _ (range_coordExtend h)), fun v => coordExtend_shift h v⟩

/-- The two-block Springer fibre is a closed subscheme. -/
theorem exists_springerFibre (h : 2 * m ≤ N) :
    ∃ (S : Scheme.{0}) (s : S ⟶ Spec (.of ℂ)) (PS : PointsModel m (2 * m) s),
      ∀ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)) (P : PointsModel N (2 * m) p),
        ∃ ι : S ⟶ Y, IsClosedImmersion ι ∧ ι ≫ p = s ∧
          ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A),
            ((∃ h, g.1 = h ≫ ι) ↔
              (P.pointsEquiv A g).space (Fin.last (2 * m)) = LinearMap.ker (shift A N ^ m)) ∧
            ∀ h : complexAlgebraPoints s A, g.1 = h.1 ≫ ι →
              (PS.pointsEquiv A h).AgreeBelow m (P.pointsEquiv A g) := by
  have hm : m ≤ N := by omega
  obtain ⟨M, fr, hfr⟩ := exists_surjective_frames (N := m) (n := 2 * m) le_rfl
  obtain ⟨PS⟩ := nonempty_pointsModel_chainScheme hfr
  refine ⟨_, chainSchemeStr fr, PS, fun Y p P => ?_⟩
  obtain ⟨ι, hι, hg⟩ := exists_hom_of_chainMap PS P (fun A _ _ => Chain.extend hm)
    fun A B _ _ _ _ f L => (Chain.map_extend f.toRingHom hm L).symm
  have : IsProper p := isProper_of_isProjectiveOverComplex (geometry_of_pointsModel h P).2.2.2
  have hproper : IsProper ι := by
    have : IsProper (ι ≫ p) :=
      hι ▸ isProper_of_isProjectiveOverComplex (isProjectiveOverComplex_chainScheme fr)
    exact IsProper.of_comp ι p
  have hmono : Mono ι := by
    refine ⟨fun {Z} t t' e => ?_⟩
    refine eq_of_forall_complexAlgebraPoints (p := t ≫ chainSchemeStr fr) fun A _ _ g => ?_
    have ht : t' ≫ chainSchemeStr fr = t ≫ chainSchemeStr fr := by
      rw [← hι, ← Category.assoc, ← Category.assoc, e]
    let g₁ : complexAlgebraPoints (chainSchemeStr fr) A := ⟨g.1 ≫ t, (Category.assoc _ _ _).trans g.2⟩
    let g₂ : complexAlgebraPoints (chainSchemeStr fr) A :=
      ⟨g.1 ≫ t', (Category.assoc _ _ _).trans ((congrArg (g.1 ≫ ·) ht).trans g.2)⟩
    obtain ⟨g₁', h₁⟩ := exists_point_comp ι hι g₁
    have h₂ : g₁'.1 = g₂.1 ≫ ι :=
      h₁.trans (by simp only [g₁, g₂, Category.assoc, e])
    exact congrArg Subtype.val ((PS.pointsEquiv A).injective
      (Chain.extend_injective hm ((hg A g₁ g₁' h₁).symm.trans (hg A g₂ g₁' h₂))))
  refine ⟨ι, (IsClosedImmersion.iff_isProper_and_mono ι).2 ⟨hproper, hmono⟩, hι,
    fun A _ _ g => ⟨⟨?_, fun hL => ?_⟩, fun h' hgh => ?_⟩⟩
  · rintro ⟨t, ht⟩
    have hts : t ≫ chainSchemeStr fr = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
      rw [← hι, ← Category.assoc, ← ht, g.2]
    rw [hg A ⟨t, hts⟩ g ht]
    exact Chain.space_last_extend hm _
  · obtain ⟨L₀, hL₀⟩ := Chain.exists_extend_eq_of_space_last hm _ hL
    obtain ⟨t, ht⟩ := (PS.pointsEquiv A).surjective L₀
    obtain ⟨g', hg'⟩ := exists_point_comp ι hι t
    have : g' = g := (P.pointsEquiv A).injective (by rw [hg A t g' hg', ht, hL₀])
    exact ⟨t.1, this ▸ hg'⟩
  · rw [hg A h' g hgh]
    have := (PS.pointsEquiv A h').agreeBelow_extend le_rfl hm
    rwa [Chain.extend_self] at this

end CautisKamnitzer
