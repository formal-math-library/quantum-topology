import Canon.Lemmas.Bordism.Higher.StableSlab

/-!
# Slabs between heights of a bordism

The slab of a bordism between two of its cutting heights has a class, also when the heights are
equal. These classes compose, and the class of a track of cut heights is that of a diffeomorphism.

## Main definitions

* `HigherBord.heightSlab c c' s S`: the part of a family over the point `s` of the simplex between
  the heights `c` and `c'`, with levels from `0` to `1`.

## Main results

* `HigherBord.PBordSimplex.heightSlab_comp`: slabs between cutting heights compose.
* `HigherBord.PBordSimplex.exists_diffeo_of_cut`: tracks of cut heights are diffeomorphisms.
-/

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace HigherBord

open Unoriented.BordismB (ClosedManifold)
open Unoriented (BordismB)

variable {k : ℕ} {M N P : ClosedManifold k}

/-- A slab with its levels moved by an affine map. -/
theorem IsSlab.rescale {r : ℕ} {T T' : Set ((Fin r → ℝ) × ℝ)} {e : M.carrier → Fin r → ℝ}
    {e' : N.carrier → Fin r → ℝ} {f : M ⟶ N} {u v u' v' a b : ℝ} (ha : 0 < a)
    (hu : a * u + b = u') (hv : a * v + b = v') (hT : ∀ x t, (x, t) ∈ T ↔ (x, a * t + b) ∈ T')
    (hf : IsSlab T u v e e' f) : IsSlab T' u' v' e e' f := by
  obtain ⟨W, J, ⟨⟨hJ, hJi, hJd⟩, hJr, hJ0, hJ1⟩, rfl⟩ := hf
  let A : (Fin r → ℝ) × ℝ → (Fin r → ℝ) × ℝ := fun y => (y.1, a * y.2 + b)
  let A' : (Fin r → ℝ) × ℝ → (Fin r → ℝ) × ℝ := fun y => (y.1, (y.2 - b) / a)
  have hA : ContDiff ℝ ∞ A :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have hA' : ContDiff ℝ ∞ A' := contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const _)
  have hA'A : ∀ y, A' (A y) = y := fun y => Prod.ext rfl <| by
    show (a * y.2 + b - b) / a = y.2
    field_simp
    ring
  have hAA' : ∀ y, A (A' y) = y := fun y => Prod.ext rfl <| by
    show a * ((y.2 - b) / a) + b = y.2
    field_simp
    ring
  have hs := hA.contMDiff.comp hJ
  have hI : ∀ t, t ∈ Icc u v ↔ a * t + b ∈ Icc u' v' := fun t => by
    subst hu hv
    simp only [mem_Icc, add_le_add_iff_right, mul_le_mul_iff_of_pos_left ha]
  refine ⟨W, A ∘ J, ⟨⟨hs, fun x y h => hJi ?_, fun x =>
    injective_mfderiv_of_comp_eq hs hA' (fun y => hA'A (J y)) (hJd x)⟩, ?_, fun x => ?_,
    fun x => ?_⟩, rfl⟩
  · exact (hA'A _).symm.trans ((congrArg A' h).trans (hA'A _))
  · rw [range_comp, hJr]
    refine Set.ext fun y => ⟨?_, fun ⟨h, h'⟩ => ⟨A' y, ⟨?_, ?_⟩, hAA' y⟩⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨(hT _ _).1 hx, (hI _).1 hx'⟩
    · exact (hT _ _).2 ((congrArg (· ∈ T') (hAA' y)).mpr h)
    · exact (hI _).2 ((congrArg (fun z : (Fin r → ℝ) × ℝ => z.2 ∈ Icc u' v') (hAA' y)).mpr h')
  · exact (congrArg A (hJ0 x)).trans (Prod.ext rfl hu)
  · exact (congrArg A (hJ1 x)).trans (Prod.ext rfl hv)

/-- Closed manifolds embedded in one place of `ℝ^∞` are diffeomorphic. -/
theorem IsStablyPlaced.exists_diffeo {F : Set (ℕ → ℝ)} {j : M.carrier → ℕ → ℝ}
    {j' : N.carrier → ℕ → ℝ} (h : IsStablyPlaced F j) (h' : IsStablyPlaced F j') :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N.carrier, ∀ x, j' (φ x) = j x := by
  have hR : ∃ R, F ⊆ range (extendZero R) := by
    obtain ⟨r, e, -, hj, rfl⟩ := h
    exact ⟨r, range_subset_iff.2 fun x => ⟨e x, hj x⟩⟩
  obtain ⟨R, hR⟩ := hR
  obtain ⟨e, he, hj⟩ := h.exists_isPlaced hR
  obtain ⟨e', he', hj'⟩ := h'.exists_isPlaced hR
  obtain ⟨φ, hφ⟩ := he.exists_diffeo he'
  exact ⟨φ, fun x => by rw [← hj', hφ, hj]⟩

/-- The outgoing end of a slab under another name. -/
theorem IsStableSlab.relabelOut {S : Set ((ℕ → ℝ) × ℝ)} {j : M.carrier → ℕ → ℝ}
    {j' : N.carrier → ℕ → ℝ} {f : M ⟶ N} (h : IsStableSlab S j j' f) {i : P.carrier → ℕ → ℝ}
    (φ : N.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ P.carrier) (hφ : ∀ x, i (φ x) = j' x) :
    IsStableSlab S j i (f ≫ diffeoClass φ) := by
  obtain ⟨r, T, e, e', hf, hT, he, he'⟩ := h
  exact ⟨r, T, e, e' ∘ φ.symm, hf.relabelOut φ fun x => congrArg e' (φ.symm_apply_apply x), hT, he,
    fun y => (he' _).trans (by rw [← hφ, φ.apply_symm_apply])⟩

/-- The incoming end of a slab under another name. -/
theorem IsStableSlab.relabelIn {S : Set ((ℕ → ℝ) × ℝ)} {j : M.carrier → ℕ → ℝ}
    {j' : N.carrier → ℕ → ℝ} {f : M ⟶ N} (h : IsStableSlab S j j' f) {i : P.carrier → ℕ → ℝ}
    (φ : P.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ M.carrier) (hφ : ∀ x, j (φ x) = i x) :
    IsStableSlab S i j' (diffeoClass φ ≫ f) := by
  obtain ⟨r, T, e, e', hf, hT, he, he'⟩ := h
  exact ⟨r, T, e ∘ φ, e', hf.relabelIn φ fun _ => rfl, hT, fun x => (he _).trans (hφ x), he'⟩

/-- The class of a slab with constant sections is an identity. -/
theorem IsStablyPlaced.isStableSlab_id {F : Set (ℕ → ℝ)} {j : M.carrier → ℕ → ℝ}
    (h : IsStablyPlaced F j) : IsStableSlab (Prod.fst ⁻¹' F) j j (𝟙 M) := by
  obtain ⟨r, e, ⟨he, hei, hed⟩, hj, rfl⟩ := h
  have h1 := isSlab_isotopy (T := slabPoint ⁻¹' (Prod.fst ⁻¹' range j)) (a := fun _ => e)
    (he.comp contMDiff_snd) (fun _ _ => hei) (fun _ _ => hed) fun t _ p => by
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, extendZero_injective r ((hj x).trans hx)⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, (hj x).symm⟩
  have h2 := IsSlab.isStableSlab (S := Prod.fst ⁻¹' range j) r
    (fun y ⟨x, hx⟩ => ⟨e x, (hj x).trans hx⟩) h1
  rwa [show extendZero r ∘ e = j from funext hj] at h2

/-- The class of a slab with constant sections is that of a diffeomorphism. -/
theorem IsStablyPlaced.isStableSlab {F : Set (ℕ → ℝ)} {j : M.carrier → ℕ → ℝ}
    (h : IsStablyPlaced F j) {j' : N.carrier → ℕ → ℝ} (φ : M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N.carrier)
    (hφ : ∀ x, j' (φ x) = j x) : IsStableSlab (Prod.fst ⁻¹' F) j j' (diffeoClass φ) := by
  have h1 := h.isStableSlab_id.relabelOut φ hφ
  rwa [Category.id_comp] at h1

variable {l : ℕ} {K : Fin 1 → ℕ}

/-- The part of a family over the point `s` of the simplex between the heights `c` and `c'`, with
levels from `0` to `1`. -/
def heightSlab (c c' : ℝ) (s : ExtSimplex l) (S : Set (TotalInf 1 l)) : Set ((ℕ → ℝ) × ℝ) :=
  levelTrack (fun t => (c' - c) * t + c) (fun _ => s) S

/-- The slab from a height to itself has constant sections. -/
theorem heightSlab_self (c : ℝ) (s : ExtSimplex l) (S : Set (TotalInf 1 l)) :
    heightSlab c c s S = Prod.fst ⁻¹' levelFibre c s S := by
  refine Set.ext fun y => ?_
  show (y.1, (fun _ => (c - c) * y.2 + c), s) ∈ S ↔ (y.1, (fun _ => c), s) ∈ S
  rw [sub_self, zero_mul, zero_add]

namespace PBordSimplex

variable {r : ℕ} (σ : PBordSimplex r (1 + k) 1 K l)

/-- The fibre over a cut height is a closed manifold. -/
theorem exists_isStablyPlaced {c : ℝ} {s : ExtSimplex l}
    (hbox : (σ.I 0).a 0 s < c ∧ c < (σ.I 0).b (Fin.last (K 0)) s) (hcut : (σ.I 0).IsCut c s) :
    ∃ (M : ClosedManifold k) (j : M.carrier → ℕ → ℝ),
      IsStablyPlaced (levelFibre c s (Total.toInf '' σ.M)) j := by
  let L := (ContinuousLinearEquiv.prodUnique ℝ (Fin (r + 1) → ℝ) (Fin 0 → ℝ)).symm
  have hc := isCompact_track σ (L := L) (h := fun _ => c) (q := fun _ => s) continuous_const
    continuous_const isCompact_univ fun _ _ => hbox
  have hF : IsSubmanifold k (track L (fun _ => c) (fun _ => s) (Total.toInf '' σ.M)) :=
    IsSubmanifold.of_isSubmersiveOnAt fun z hz => by
      have h := σ.isSubmersiveOnAt_track (L := L) (h := fun _ => c) (q := fun _ => s) contDiff_const
        contDiff_const hz hcut
      rwa [Module.finrank_zero_of_subsingleton] at h
  obtain ⟨M, e, he, he'⟩ := exists_isPlaced (by simpa using hc) hF
  refine ⟨M, fun x => extendZero (r + 1) (e x), r + 1, e, he, fun _ => rfl, Set.ext fun v => ?_⟩
  constructor
  · rintro ⟨x, rfl⟩
    exact he'.subset (mem_range_self x)
  · intro hv
    obtain ⟨w, rfl⟩ := σ.fst_mem_range_of_mem hv
    obtain ⟨x, rfl⟩ := he'.superset hv
    exact ⟨x, rfl⟩

/-- The class of a track of cut heights is that of a diffeomorphism. -/
theorem exists_diffeo_of_cut {h : ℝ → ℝ} {q : ℝ → ExtSimplex l} (hh : ContDiff ℝ ∞ h)
    (hq : ContDiff ℝ ∞ fun b => (q b).1) (hbox : ∀ s ∈ Icc (0 : ℝ) 1,
      (σ.I 0).a 0 (q s) < h s ∧ h s < (σ.I 0).b (Fin.last (K 0)) (q s))
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, (σ.I 0).IsCut (h s) (q s)) {j : M.carrier → ℕ → ℝ}
    (hj : IsStablyPlaced (levelFibre (h 0) (q 0) (Total.toInf '' σ.M)) j) {j' : N.carrier → ℕ → ℝ}
    (hj' : IsStablyPlaced (levelFibre (h 1) (q 1) (Total.toInf '' σ.M)) j') {f : M ⟶ N}
    (hf : IsStableSlab (levelTrack h q (Total.toInf '' σ.M)) j j' f) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N.carrier, f = diffeoClass φ := by
  obtain ⟨e, he, hej⟩ := hj.exists_isPlaced (R := r + 1) fun _ hv => σ.fst_mem_range_of_mem hv
  obtain ⟨e', he', hej'⟩ := hj'.exists_isPlaced (R := r + 1) fun _ hv => σ.fst_mem_range_of_mem hv
  have hT := σ.slabFamily_track (h := fun b => h b.2) (q := fun b => q b.2) (hh.comp contDiff_snd)
    (hq.comp contDiff_snd) (fun b _ hb => hbox _ hb) fun b _ hb => Or.inl (hcut _ hb)
  obtain ⟨φ, hφ⟩ := hT.exists_side (Or.inl rfl) he he'
  have h1 := IsSlab.isStableSlab (S := levelTrack h q (Total.toInf '' σ.M)) (r + 1)
    (fun _ hy => σ.fst_mem_range_of_mem hy) hφ
  rw [show extendZero (r + 1) ∘ e = j from funext hej,
    show extendZero (r + 1) ∘ e' = j' from funext hej'] at h1
  exact ⟨φ, hf.unique h1⟩

/-- The slab between two heights, as a part of the family. -/
theorem isSlab_of_heightSlab (s : ExtSimplex l) {c c' : ℝ} (hc : c < c')
    (hbox : (σ.I 0).a 0 s < c) (hbox' : c' < (σ.I 0).b (Fin.last (K 0)) s)
    (hcut : (σ.I 0).IsCut c s) (hcut' : (σ.I 0).IsCut c' s)
    {e : M.carrier → Fin (r + 1) → ℝ}
    (he : IsPlaced {v | extendZero (r + 1) v ∈ levelFibre c s (Total.toInf '' σ.M)} e)
    {e' : N.carrier → Fin (r + 1) → ℝ}
    (he' : IsPlaced {v | extendZero (r + 1) v ∈ levelFibre c' s (Total.toInf '' σ.M)} e')
    {j : M.carrier → ℕ → ℝ} (hj : ∀ x, extendZero (r + 1) (e x) = j x) {j' : N.carrier → ℕ → ℝ}
    (hj' : ∀ x, extendZero (r + 1) (e' x) = j' x) {f : M ⟶ N}
    (hf : IsStableSlab (heightSlab c c' s (Total.toInf '' σ.M)) j j' f) :
    IsSlab (slabPoint ⁻¹' levelTrack id (fun _ => s) (Total.toInf '' σ.M)) c c' e e' f := by
  have h0 : (c' - c) * 0 + c = c := by ring
  have h1 : (c' - c) * 1 + c = c' := by ring
  have hd : ∀ t, HasDerivAt (fun t => (c' - c) * t + c) (c' - c) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (c' - c)).add_const c
  refine IsSlab.rescale (T := slabPoint ⁻¹' heightSlab c c' s (Total.toInf '' σ.M)) (sub_pos.2 hc)
    h0 h1 (fun _ _ => Iff.rfl) (σ.isSlab_of_isStableSlab (by fun_prop) contDiff_const
      (fun t ht => ⟨?_, ?_⟩) (fun t ht => ?_) (by rwa [h0]) (by rwa [h1]) hj hj' hf)
  · nlinarith [ht.1]
  · nlinarith [ht.2]
  · rcases ht.1.eq_or_lt with rfl | ht0
    · exact Or.inl (by rwa [h0])
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact Or.inl (by rwa [h1])
    refine Or.inr ⟨⟨ht0, ht1⟩, ?_, by simp⟩
    rw [fderiv_apply_one_eq_deriv, (hd t).deriv]
    exact (sub_pos.2 hc).ne'

/-- **Slabs between cut heights compose.** -/
theorem heightSlab_comp (s : ExtSimplex l) {c₀ c₁ c₂ : ℝ} (h01 : c₀ ≤ c₁) (h12 : c₁ ≤ c₂)
    (hbox₀ : (σ.I 0).a 0 s < c₀) (hbox₂ : c₂ < (σ.I 0).b (Fin.last (K 0)) s)
    (hcut₀ : (σ.I 0).IsCut c₀ s) {i : Fin (K 0 + 1)} (hi : (σ.I 0).a i s < c₁)
    (hi' : c₁ < (σ.I 0).b i s) (hcut₂ : (σ.I 0).IsCut c₂ s)
    {a : M.carrier → ℕ → ℝ} (ha : IsStablyPlaced (levelFibre c₀ s (Total.toInf '' σ.M)) a)
    {b : N.carrier → ℕ → ℝ} (hb : IsStablyPlaced (levelFibre c₁ s (Total.toInf '' σ.M)) b)
    {c : P.carrier → ℕ → ℝ} (hc : IsStablyPlaced (levelFibre c₂ s (Total.toInf '' σ.M)) c)
    {f : M ⟶ N} (hf : IsStableSlab (heightSlab c₀ c₁ s (Total.toInf '' σ.M)) a b f)
    {g : N ⟶ P} (hg : IsStableSlab (heightSlab c₁ c₂ s (Total.toInf '' σ.M)) b c g) :
    IsStableSlab (heightSlab c₀ c₂ s (Total.toInf '' σ.M)) a c (f ≫ g) := by
  rcases h01.eq_or_lt with rfl | h01
  · obtain ⟨φ, hφ⟩ := ha.exists_diffeo hb
    rw [heightSlab_self] at hf
    rw [hf.unique (ha.isStableSlab φ hφ)]
    exact hg.relabelIn φ hφ
  rcases h12.eq_or_lt with rfl | h12
  · obtain ⟨φ, hφ⟩ := hb.exists_diffeo hc
    rw [heightSlab_self] at hg
    rw [hg.unique (hb.isStableSlab φ hφ)]
    exact hf.relabelOut φ hφ
  obtain ⟨a', ha', haa⟩ := ha.exists_isPlaced (R := r + 1) fun _ hv => σ.fst_mem_range_of_mem hv
  obtain ⟨b', hb', hbb⟩ := hb.exists_isPlaced (R := r + 1) fun _ hv => σ.fst_mem_range_of_mem hv
  obtain ⟨c', hc', hcc⟩ := hc.exists_isPlaced (R := r + 1) fun _ hv => σ.fst_mem_range_of_mem hv
  have hf' := σ.isSlab_of_heightSlab s h01 hbox₀ (h12.trans hbox₂) hcut₀ ⟨i, hi.le, hi'.le⟩ ha' hb'
    haa hbb hf
  have hg' := σ.isSlab_of_heightSlab s h12 (hbox₀.trans h01) hbox₂ ⟨i, hi.le, hi'.le⟩ hcut₂ hb' hc'
    hbb hcc hg
  obtain ⟨ε, hε, h0, h1, h2, h3⟩ : ∃ ε > 0, c₀ ≤ c₁ - ε ∧ c₁ + ε ≤ c₂ ∧ (σ.I 0).a i s ≤ c₁ - ε ∧
      c₁ + ε ≤ (σ.I 0).b i s := by
    refine ⟨min (min (c₁ - c₀) (c₂ - c₁)) (min (c₁ - (σ.I 0).a i s) ((σ.I 0).b i s - c₁)),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)), ?_, ?_, ?_,
      ?_⟩
    · linarith [(min_le_left (min (c₁ - c₀) (c₂ - c₁)) (min (c₁ - (σ.I 0).a i s)
        ((σ.I 0).b i s - c₁))).trans (min_le_left _ _)]
    · linarith [(min_le_left (min (c₁ - c₀) (c₂ - c₁)) (min (c₁ - (σ.I 0).a i s)
        ((σ.I 0).b i s - c₁))).trans (min_le_right _ _)]
    · linarith [(min_le_right (min (c₁ - c₀) (c₂ - c₁)) (min (c₁ - (σ.I 0).a i s)
        ((σ.I 0).b i s - c₁))).trans (min_le_left _ _)]
    · linarith [(min_le_right (min (c₁ - c₀) (c₂ - c₁)) (min (c₁ - (σ.I 0).a i s)
        ((σ.I 0).b i s - c₁))).trans (min_le_right _ _)]
  have hK := isCompact_track σ (L := ContinuousLinearEquiv.refl ℝ ((Fin (r + 1) → ℝ) × ℝ))
    (h := id) (q := fun _ => s) continuous_id continuous_const (isCompact_Icc (a := c₁ - ε)
      (b := c₁ + ε)) fun t ht => ⟨hbox₀.trans_le (h0.trans ht.1), (ht.2.trans h1).trans_lt hbox₂⟩
  have hS := hf'.comp hε h0 h1 hK (fun y hy hy' => ?_) hb' hg'
  · have h02 : c₂ - c₀ ≠ 0 := (sub_pos.2 (h01.trans h12)).ne'
    have h4 := hS.rescale (T' := slabPoint ⁻¹' heightSlab c₀ c₂ s (Total.toInf '' σ.M))
      (u' := 0) (v' := 1) (a := (c₂ - c₀)⁻¹) (b := -((c₂ - c₀)⁻¹ * c₀))
      (inv_pos.2 (sub_pos.2 (h01.trans h12))) (by ring) (by field_simp; ring) fun x t => by
        have h5 : (c₂ - c₀) * ((c₂ - c₀)⁻¹ * t + -((c₂ - c₀)⁻¹ * c₀)) + c₀ = t := by
          field_simp
          ring
        show (extendZero (r + 1) x, (fun _ : Fin 1 => t), s) ∈ Total.toInf '' σ.M ↔
          (extendZero (r + 1) x, (fun _ : Fin 1 => (c₂ - c₀) *
            ((c₂ - c₀)⁻¹ * t + -((c₂ - c₀)⁻¹ * c₀)) + c₀), s) ∈ Total.toInf '' σ.M
        rw [h5]
    have h5 := h4.isStableSlab (r + 1) fun _ hy => σ.fst_mem_range_of_mem hy
    rwa [show extendZero (r + 1) ∘ a' = a from funext haa,
      show extendZero (r + 1) ∘ c' = c from funext hcc] at h5
  · have h4 := σ.isSubmersiveOnAt_track (L := ContinuousLinearEquiv.refl ℝ ((Fin (r + 1) → ℝ) × ℝ))
      (h := id) (q := fun _ => s) contDiff_id contDiff_const hy ⟨i, h2.trans hy'.1, hy'.2.trans h3⟩
    rwa [Module.finrank_self] at h4

end PBordSimplex

end HigherBord
