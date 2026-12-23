/-
The atlas of a double coset groupoid along an extension by vector functors.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Cospan
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Parameters

/-!
# Atlases of double coset groupoids

An atlas `𝔸^r → M'` of the quotient lifts to `M`; the coefficients of `h` vectors that span the
cokernel of the layer are new parameters of an atlas `𝔸^(r + h) → M`. For a basis of the cokernel
its fibres have `n` further coordinates, those of the kernel of the layer, and `r - N` grows by
`h - n`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent.Cospan

variable {k : Type u} [Field k] {d : Cospan k}

/-- A cospan of trivial groups has a point as an atlas. -/
theorem hasAtlas_of_subsingleton [∀ A, Subsingleton (d.L.obj A)] [∀ A, Subsingleton (d.R.obj A)]
    [∀ A, Subsingleton (d.M.obj A)] : d.HasAtlas 0 0 :=
  ⟨fun _ _ ↦ 1, fun _ _ ↦ map_one _, fun A g ↦ ⟨A, 𝟙 A, Fin.elim0, Fin.elim0, (1, 1),
    isFreeExtension_id A, Subsingleton.elim _ _, fun C i w q _ ↦
      ⟨i, ⟨Category.id_comp i, fun t ↦ t.elim0, Subsingleton.elim _ _⟩,
        fun h hh ↦ by simpa using hh.1⟩⟩⟩

/-- A natural map from affine space lifts along a surjection of functors. -/
theorem exists_natural_lift {M M' : GroupFunctor k} (φ : M ⟶ M')
    (hφ : ∀ A, Function.Surjective (φ.app A)) {r : ℕ}
    (s : ∀ A : CommAlgCat.{u} k, (Fin r → A) → M'.obj A)
    (hs : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (v : Fin r → A),
      M'.map f (s A v) = s B (fun t ↦ f (v t))) :
    ∃ σ : ∀ A : CommAlgCat.{u} k, (Fin r → A) → M.obj A,
      (∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (v : Fin r → A),
        M.map f (σ A v) = σ B (fun t ↦ f (v t))) ∧ ∀ A v, φ.app A (σ A v) = s A v := by
  obtain ⟨m, hm⟩ := hφ (CommAlgCat.of k (MvPolynomial (Fin r) k)) (s _ MvPolynomial.X)
  refine ⟨fun A v ↦ M.map (CommAlgCat.ofHom (MvPolynomial.aeval v)) m, fun {A B} f v ↦ ?_,
    fun A v ↦ ?_⟩
  · rw [map_map]
    exact congrArg (fun e ↦ M.map e m) (CommAlgCat.hom_ext (MvPolynomial.comp_aeval v f.hom))
  · rw [app_map, hm, hs]
    simp

namespace Extension

variable {d' : Cospan k} {VL VR V : Type u} [AddCommGroup VL] [Module k VL] [AddCommGroup VR]
  [Module k VR] [AddCommGroup V] [Module k V] (E : d.Extension d' VL VR V) {n h : ℕ}

/-- **Atlases lift along an extension by vector functors**, with the coefficients of vectors that
span the cokernel of the layer as new parameters. -/
theorem isAtlas {w : Fin h → V}
    (S : LinearSolver (E.difference.coprod (Fintype.linearCombination k w)) n 0) {ι κ : Type*}
    (e : ι ⊕ Fin h ≃ κ) {N : ℕ} {σ : ∀ A : CommAlgCat.{u} k, (ι → A) → d.M.obj A}
    (hσ : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (v : ι → A),
      d.M.map f (σ A v) = σ B fun t ↦ f (v t))
    (H : d'.IsAtlas (fun A v ↦ E.extM.proj.app A (σ A v)) N) :
    d.IsAtlas (fun A v ↦ σ A (fun t ↦ v (e (.inl t))) *
      E.extM.incl A (combine w fun t ↦ v (e (.inr t)))) (N + n) := by
  refine ⟨fun {A B} f v ↦ ?_, fun A g ↦ ?_⟩
  · simp only [map_mul, hσ, VectorExtension.map_incl, tensorMap_combine]
  obtain ⟨B₁, j₁, x₁, v₁, p', hfree₁, hp', huniv⟩ := H.exists_fibre A (E.extM.proj.app A g)
  obtain ⟨l, hl⟩ := E.extL.proj_surjective B₁ p'.1
  obtain ⟨r₁, hr⟩ := E.extR.proj_surjective B₁ p'.2
  obtain ⟨c, hc⟩ := E.exists_obstruction (m := σ B₁ v₁) (m' := d.M.map j₁ g) (l := l) (r := r₁)
    (by rw [app_map, hl, hr]; exact hp')
  obtain ⟨B₂, q, y, u, b₂, hfree₂, hu, hsol⟩ := S.exists_universal_parameters B₁ (-c)
  have key {C : CommAlgCat.{u} k} (f : B₁ ⟶ C) (a : ι → C) (b : Fin h → C)
      (ha : ∀ t, f (v₁ t) = a t) (x : C ⊗[k] (VL × VR)) :
      d.Carries (σ C a * E.extM.incl C (combine w b)) (d.M.map (j₁ ≫ f) g)
        (E.lift (d.L.map f l) (d.R.map f r₁) x) ↔
      E.difference.lTensor C x + combine w b = tensorMap V f (-c) := by
    refine (E.equation_iff (c := tensorMap V f c + combine w b) ?_ x).trans
      (by rw [map_neg, neg_add, ← sub_eq_add_neg, eq_sub_iff_add_eq])
    rw [← funext ha, ← hσ, app_map, app_map, ← map_map, E.extM.incl_add, ← E.extM.map_incl,
      ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, hc]
  refine ⟨B₂, j₁ ≫ q, Fin.append (fun t ↦ q (x₁ t)) y,
    fun t ↦ Sum.elim (fun t ↦ q (v₁ t)) b₂ (e.symm t), E.lift (d.L.map q l) (d.R.map q r₁) u,
    hfree₁.trans hfree₂, ?_, fun C i w' p hp ↦ ?_⟩
  · simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    exact (key q _ _ (fun _ ↦ rfl) u).mpr hu
  have hp₁ := E.carries_proj hp
  simp only [map_mul, VectorExtension.proj_incl, mul_one, app_map] at hp₁
  obtain ⟨h₁, ⟨hj, hv, hproj⟩, h₁uniq⟩ := huniv C i _ _ hp₁
  obtain ⟨b, rfl⟩ := E.exists_lift (l := d.L.map h₁ l) (r := d.R.map h₁ r₁) (q := p)
    (by rw [app_map, hl]; exact (congrArg Prod.fst hproj).symm)
    (by rw [app_map, hr]; exact (congrArg Prod.snd hproj).symm)
  obtain ⟨h₂, ⟨hq, hb, hb₂⟩, h₂uniq⟩ := hsol C h₁ b (fun t ↦ w' (e (.inr t)))
    ((key h₁ _ _ hv b).mp (by rw [hj]; exact hp))
  refine ⟨h₂, ⟨by rw [Category.assoc, hq, hj], fun t ↦ ?_,
    by rw [E.mapArrow_lift, hb, map_map, map_map, hq]⟩, fun f hf ↦ ?_⟩
  · obtain ⟨t | t, rfl⟩ := e.surjective t
    · rw [← hv, ← hq, CommAlgCat.comp_apply]
      simp
    · rw [← hb₂]
      simp
  have hf' := hf.2.2
  rw [E.mapArrow_lift, map_map, map_map] at hf'
  have e₁ : q ≫ f = h₁ := by
    refine h₁uniq _ ⟨by simpa [Category.assoc] using hf.1, fun t ↦ ?_, Prod.ext ?_ ?_⟩
    · rw [← hf.2.1, CommAlgCat.comp_apply]
      simp
    · have := congrArg (fun q ↦ E.extL.proj.app C q.1) hf'
      simp only [mapArrow, ← hl, ← app_map]
      simpa [lift, VectorExtension.proj_incl, app_map] using this
    · have := congrArg (fun q ↦ E.extR.proj.app C q.2) hf'
      simp only [mapArrow, ← hr, ← app_map]
      simpa [lift, VectorExtension.proj_incl, app_map] using this
  rw [e₁] at hf'
  exact h₂uniq f ⟨e₁, E.lift_injective _ _ hf', fun t ↦ by rw [← hf.2.1]; simp⟩

/-- Atlases lift along an extension by vector functors. -/
theorem hasAtlas (S : LinearSolver E.difference n h) {r N : ℕ} (H : d'.HasAtlas r N) :
    d.HasAtlas (r + h) (N + n) := by
  obtain ⟨s, hs⟩ := H
  obtain ⟨σ, hσ, hσs⟩ := exists_natural_lift E.extM.proj E.extM.proj_surjective s hs.map_apply
  exact ⟨_, E.isAtlas S.coprod finSumFinEquiv hσ (by simpa only [hσs] using hs)⟩

end Extension

end BunUnipotent.Cospan
