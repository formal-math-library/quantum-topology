import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.Charts
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint

/-!
# Representability by affine charts over a field

A Zariski sheaf on schemes over `k` with charts `Spec (B i)` is representable once, on spectra of
`k`-algebras, each chart is a monomorphism, being in a chart is open and every point with values
in a field is in some chart.

## Main results

* `ClassicalLanglands.Picard.exists_representableBy_of_affineCharts`.
-/

universe w u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k]

/-- Functions of a presheaf along equal composites. -/
theorem map_map_op {F : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ Type w}
    {A B C : Over (Spec (CommRingCat.of k))} (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (w : f ≫ g = h)
    (s : F.obj (op C)) : F.map f.op (F.map g.op s) = F.map h.op s := by
  subst w
  rw [op_comp, Functor.map_comp_apply]

/-- A point with values in a field of the spectrum of an algebra is given by a map of algebras. -/
theorem exists_algHom_of_point {R : Type u} [CommRing R] [Algebra k R] {K : Type u} [Field K]
    (t : Spec (.of K) ⟶ Spec (.of R)) :
    ∃ (_ : Algebra k K) (g : R →ₐ[k] K), Spec.map (CommRingCat.ofHom g.toRingHom) = t := by
  let : Algebra k K := ((Spec.preimage t).hom.comp (algebraMap k R)).toAlgebra
  exact ⟨inferInstance, { (Spec.preimage t).hom with commutes' := fun _ ↦ rfl },
    Spec.map_preimage t⟩

/-- **Representability** of a sheaf by affine charts, with conditions on spectra of algebras. -/
theorem exists_representableBy_of_affineCharts
    {F : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ Type w}
    (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over _) F) {ι : Type u} (B : ι → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)] (u : ∀ i, F.obj (op (specOver k (B i))))
    (hmono : ∀ i (R : Type u) [CommRing R] [Algebra k R] (φ φ' : B i →ₐ[k] R),
      F.map (specOverMap φ).op (u i) = F.map (specOverMap φ').op (u i) → φ = φ')
    (hopen : ∀ i (R : Type u) [CommRing R] [Algebra k R] (s : F.obj (op (specOver k R)))
      (K : Type u) [Field K] [Algebra k K] (g : R →ₐ[k] K) (χ : B i →ₐ[k] K),
      F.map (specOverMap χ).op (u i) = F.map (specOverMap g).op s →
        ∃ r : R, g r ≠ 0 ∧ ∃ χ' : B i →ₐ[k] Localization.Away r,
          F.map (specOverMap χ').op (u i) =
            F.map (specOverMap (IsScalarTower.toAlgHom k R (Localization.Away r))).op s)
    (hcover : ∀ (K : Type u) [Field K] [Algebra k K] (s : F.obj (op (specOver k K))),
      ∃ i, ∃ χ : B i →ₐ[k] K, F.map (specOverMap χ).op (u i) = s) :
    ∃ (P : Over (Spec (CommRingCat.of k))) (r : F.RepresentableBy P)
      (j : ∀ i, specOver k (B i) ⟶ P),
      (∀ i, IsOpenImmersion (j i).left) ∧ (∀ p : P.left, ∃ i, p ∈ Set.range (j i).left) ∧
      ∀ i, r.homEquiv (j i) = u i := by
  refine RepresentableLocal.exists_representableBy_of_charts hF (fun i ↦ specOver k (B i)) u
    ?_ ?_ ?_
  · intro i Y _ a b hab
    obtain ⟨R, _, _, ⟨e⟩⟩ := nonempty_iso_specOver Y
    obtain ⟨φ, hφ⟩ := exists_specOverMap_eq (e.inv ≫ a)
    obtain ⟨φ', hφ'⟩ := exists_specOverMap_eq (e.inv ≫ b)
    have h := hmono i R φ φ' (by
      rw [hφ, hφ', ← map_map_op e.inv a _ rfl, ← map_map_op e.inv b _ rfl, hab])
    rw [← h, hφ] at hφ'
    exact (cancel_epi e.inv).1 hφ'
  · intro i Y _ s K _ τ ⟨a, ha⟩
    obtain ⟨R, _, _, ⟨e⟩⟩ := nonempty_iso_specOver Y
    obtain ⟨_, g, hg⟩ := exists_algHom_of_point (k := k) (R := R) (τ ≫ e.hom.left)
    let κ : specOver k K ⟶ Over.mk (τ ≫ Y.hom) := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ τ ≫ Y.hom = Spec.map _
      rw [Category.id_comp, ← Over.w e.hom, ← reassoc_of% hg]
      exact Over.w (specOverMap g))
    let τ' : Over.mk (τ ≫ Y.hom) ⟶ Y := Over.homMk τ
    have hκ : κ ≫ τ' ≫ e.hom = specOverMap g :=
      Over.OverMorphism.ext ((Category.id_comp _).trans hg.symm)
    obtain ⟨χ, hχ⟩ := exists_specOverMap_eq (κ ≫ a)
    obtain ⟨r, hr, χ', hχ'⟩ := hopen i R (F.map e.inv.op s) K g χ (by
      rw [hχ, ← map_map_op κ a _ rfl, ha, map_map_op κ τ' _ rfl,
        map_map_op (specOverMap g) e.inv (κ ≫ τ')]
      rw [← hκ]
      simp)
    let V : Y.left.Opens := e.hom.left ⁻¹ᵁ (PrimeSpectrum.basicOpen r)
    let m := specOverMap (IsScalarTower.toAlgHom k R (Localization.Away r))
    have hm : IsOpenImmersion m.left :=
      IsOpenImmersion.of_isLocalization (S := Localization.Away r) r
    have hVm : Set.range (V.ι ≫ e.hom.left) ⊆ Set.range m.left := by
      rintro _ ⟨v, rfl⟩
      refine (congrArg (fun W : Set (PrimeSpectrum R) ↦ (e.hom.left (V.ι v) ∈ W))
        (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r)).mpr ?_
      exact v.2
    refine ⟨V, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      change (τ ≫ e.hom.left) z ∈ PrimeSpectrum.basicOpen r
      rw [← hg]
      change r ∉ Ideal.comap g.toRingHom (PrimeSpectrum.asIdeal (z : PrimeSpectrum K))
      rw [Ideal.mem_comap, (Ideal.eq_bot_or_top _).resolve_right z.isPrime.ne_top,
        Ideal.mem_bot]
      exact hr
    · let l : Over.mk (V.ι ≫ Y.hom) ⟶ specOver k (Localization.Away r) :=
        Over.homMk (IsOpenImmersion.lift m.left (V.ι ≫ e.hom.left) hVm) (by
          rw [← Over.w m, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w e.hom]
          rfl)
      refine ⟨l ≫ specOverMap χ', ?_⟩
      rw [← map_map_op l (specOverMap χ') _ rfl, hχ', map_map_op l m _ rfl,
        map_map_op (l ≫ m) e.inv _ rfl]
      refine congrArg (fun q : Over.mk (V.ι ≫ Y.hom) ⟶ Y ↦ F.map q.op s) ?_
      refine (Iso.comp_inv_eq e).2 (Over.OverMorphism.ext ?_)
      exact IsOpenImmersion.lift_fac _ _ hVm
  · intro Y _ s y
    obtain ⟨R, _, _, ⟨e⟩⟩ := nonempty_iso_specOver Y
    let τ := Y.left.fromSpecResidueField y
    obtain ⟨alg, g, hg⟩ :=
      exists_algHom_of_point (k := k) (R := R) (K := Y.left.residueField y) (τ ≫ e.hom.left)
    let : Algebra k (Y.left.residueField y) := alg
    let κ : Over.mk (τ ≫ Y.hom) ⟶ specOver k (Y.left.residueField y) := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ Spec.map _ = τ ≫ Y.hom
      rw [Category.id_comp, ← Over.w e.hom, ← reassoc_of% hg]
      exact (Over.w (specOverMap g)).symm)
    have hκ : κ ≫ specOverMap g ≫ e.inv =
        Over.homMk (U := Over.mk (τ ≫ Y.hom)) τ rfl := by
      refine (cancel_mono e.hom).1 (Over.OverMorphism.ext ?_)
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (Category.id_comp _).trans hg
    obtain ⟨i, χ, hχ⟩ := hcover _ (F.map (specOverMap g ≫ e.inv).op s)
    refine ⟨i, _, inferInstance, τ, ?_, κ ≫ specOverMap χ, ?_⟩
    · change y ∈ Set.range (Y.left.fromSpecResidueField y)
      rw [Scheme.range_fromSpecResidueField]
      exact Set.mem_singleton y
    · exact (map_map_op κ (specOverMap χ) _ rfl (u i)).symm.trans
        ((congrArg (F.map κ.op) hχ).trans (map_map_op κ _ _ hκ s))

end ClassicalLanglands.Picard
