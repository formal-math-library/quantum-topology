import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion

/-!
# Quasi-coherent modules on quasi-compact quasi-separated opens, and their direct images

Sections over a quasi-compact quasi-separated open localize correctly, so the direct image along a
quasi-compact quasi-separated morphism is quasi-coherent.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {M : X.Modules}

lemma basicOpen_restrict {U V : X.Opens} (h : V ≤ U) (f : Γ(X, U)) :
    X.basicOpen (X.presheaf.map (homOfLE h).op f) = V ⊓ X.basicOpen f :=
  X.basicOpen_res f (homOfLE h).op

/-- On a quasi-compact open, a section vanishing on `D(f)` is killed by a power of `f`. -/
theorem exists_pow_smul_eq_zero_of_isCompact [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (f : Γ(X, U)) (t : Γ(M, U))
    (ht : M.res (X.basicOpen_le f) t = 0) : ∃ n : ℕ, f ^ n • t = 0 := by
  obtain ⟨s, hs, e⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp ⟨hU, U.2⟩
  have := hs.to_subtype
  have hle (i : s) : i.1.1 ≤ U := fun x hx ↦ e.ge (Set.mem_biUnion i.2 hx)
  have (i : s) : ∃ n : ℕ, M.res (hle i) (f ^ n • t) = 0 := by
    obtain ⟨n, hn⟩ := (isLocalizingOn_of_isAffineOpen i.1.2).exists_torsion
      (X.presheaf.map (homOfLE (hle i)).op f) (M.res (hle i) t) <| by
        rw [res_res, ← res_res (X.basicOpen_le f) (by rw [basicOpen_restrict]; exact inf_le_right),
          ht]
        simp [res]
    exact ⟨n, by rw [res_smul, map_pow, hn]⟩
  choose n hn using this
  refine ⟨⨆ i, n i, TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ (fun i : s ↦ i.1.1) U
    (fun i ↦ homOfLE (hle i)) (fun x hx ↦ ?_) _ _ fun i ↦ ?_⟩
  · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (e.le hx)
    exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hxi⟩
  · change M.res (hle i) _ = M.res (hle i) 0
    have hni : n i ≤ ⨆ i, n i := le_ciSup (Finite.bddAbove_range _) _
    rw [← Nat.sub_add_cancel hni, pow_add, mul_smul, res_smul, hn i]
    simp [res]

/-- A quasi-coherent module is localizing on quasi-compact quasi-separated open sets. -/
theorem isLocalizingOn_of_isCompact [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) : M.IsLocalizingOn U := by
  refine ⟨fun f x ↦ ?_, fun f t ↦ exists_pow_smul_eq_zero_of_isCompact hU f t⟩
  obtain ⟨s, hs, e⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp ⟨hU, U.2⟩
  have := hs.to_subtype
  have hle (i : s) : i.1.1 ≤ U := fun x hx ↦ e.ge (Set.mem_biUnion i.2 hx)
  have hD (i : s) : X.basicOpen (X.presheaf.map (homOfLE (hle i)).op f) ≤ X.basicOpen f := by
    rw [basicOpen_restrict]; exact inf_le_right
  let g : Γ(X, X.basicOpen f) := X.presheaf.map (homOfLE (X.basicOpen_le f)).op f
  -- lifts on the affine pieces, with one exponent
  have (i : s) := (isLocalizingOn_of_isAffineOpen (M := M) i.1.2).exists_lift
    (X.presheaf.map (homOfLE (hle i)).op f) (M.res (hD i) x)
  choose n t' ht' using this
  let N := ⨆ i, n i
  let t (i : s) : Γ(M, i.1.1) := X.presheaf.map (homOfLE (hle i)).op f ^ (N - n i) • t' i
  have ht (i : s) : M.res (X.basicOpen_le _) (t i) = M.res (hD i) (g ^ N • x) := by
    have hni : n i ≤ N := le_ciSup (Finite.bddAbove_range _) _
    rw [res_smul, ht' i, ← mul_smul, res_smul]
    conv_rhs => rw [← Nat.sub_add_cancel hni]
    simp only [g, map_mul, map_pow, pow_add, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, homOfLE_comp]
  clear_value t
  -- they agree on overlaps after multiplying by one more power
  have (p : s × s) : ∃ m : ℕ,
      M.res (inf_le_left : p.1.1.1 ⊓ p.2.1.1 ≤ p.1.1.1)
          (X.presheaf.map (homOfLE (hle p.1)).op f ^ m • t p.1) =
        M.res (inf_le_right : p.1.1.1 ⊓ p.2.1.1 ≤ p.2.1.1)
          (X.presheaf.map (homOfLE (hle p.2)).op f ^ m • t p.2) := by
    let W := p.1.1.1 ⊓ p.2.1.1
    have hW : IsCompact (W : Set X) :=
      hU' p.1.1.1 p.2.1.1 (hle p.1) p.1.1.1.2 p.1.1.2.isCompact (hle p.2) p.2.1.1.2
        p.2.1.2.isCompact
    have hWU : W ≤ U := inf_le_left.trans (hle p.1)
    obtain ⟨m, hm⟩ := exists_pow_smul_eq_zero_of_isCompact hW
      (X.presheaf.map (homOfLE hWU).op f)
      (M.res inf_le_left (t p.1) - M.res inf_le_right (t p.2)) <| by
        have h₁ : X.basicOpen (X.presheaf.map (homOfLE hWU).op f) ≤
            X.basicOpen (X.presheaf.map (homOfLE (hle p.1)).op f) := by
          simp only [basicOpen_restrict]; exact inf_le_inf_right _ inf_le_left
        have h₂ : X.basicOpen (X.presheaf.map (homOfLE hWU).op f) ≤
            X.basicOpen (X.presheaf.map (homOfLE (hle p.2)).op f) := by
          simp only [basicOpen_restrict]; exact inf_le_inf_right _ inf_le_right
        change M.presheaf.map _ _ = 0
        rw [map_sub, sub_eq_zero]
        change M.res _ (M.res _ _) = M.res _ (M.res _ _)
        rw [res_res, res_res, ← res_res (X.basicOpen_le _) h₁, ht,
          ← res_res (X.basicOpen_le _) h₂, ht, res_res, res_res]
    refine ⟨m, ?_⟩
    rw [res_smul, res_smul]
    rw [smul_sub, sub_eq_zero] at hm
    simpa only [map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp] using hm
  choose m hm using this
  let K := ⨆ p, m p
  obtain ⟨y, hy, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ (fun i : s ↦ i.1.1) U
    (fun i ↦ homOfLE (hle i)) (fun z hz ↦ by
      obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (e.le hz)
      exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hzi⟩)
    (fun i ↦ X.presheaf.map (homOfLE (hle i)).op f ^ K • t i) (fun i j ↦ by
      change M.res inf_le_left _ = M.res inf_le_right _
      dsimp only
      have hK : m (i, j) ≤ K := le_ciSup (Finite.bddAbove_range _) (i, j)
      rw [← Nat.sub_add_cancel hK, pow_add, pow_add, mul_smul, mul_smul, res_smul,
        res_smul (inf_le_right : i.1.1 ⊓ j.1.1 ≤ j.1.1) _ (_ • t j), hm (i, j)]
      simp only [map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        homOfLE_comp])
  refine ⟨K + N, y, TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩
    (fun i : s ↦ X.basicOpen (X.presheaf.map (homOfLE (hle i)).op f)) _
    (fun i ↦ homOfLE (hD i)) (fun z hz ↦ ?_) _ _ fun i ↦ ?_⟩
  · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (e.le (X.basicOpen_le f hz))
    exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, by rw [basicOpen_restrict]; exact ⟨hzi, hz⟩⟩
  · change M.res (hD i) (M.res _ y) = M.res (hD i) _
    rw [res_res, ← res_res (hle i) (X.basicOpen_le _)]
    have hyi : M.res (hle i) y = X.presheaf.map (homOfLE (hle i)).op f ^ K • t i := hy i
    rw [hyi, res_smul, ht i, pow_add, mul_smul, res_smul (hD i) (g ^ K)]
    simp only [g, map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp]

/-- The direct image of a quasi-coherent module along a quasi-compact quasi-separated morphism
is quasi-coherent. -/
theorem isQuasicoherent_pushforward_obj (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [M.IsQuasicoherent] : ((Scheme.Modules.pushforward f).obj M).IsQuasicoherent := by
  refine (isQuasicoherent_iff_forall_isLocalizingOn _).mpr fun U hU ↦ ?_
  have hW : IsCompact (f ⁻¹ᵁ U : Set X) :=
    QuasiCompact.isCompact_preimage _ U.2 hU.isCompact
  have hW' : IsQuasiSeparated (f ⁻¹ᵁ U : Set X) :=
    f.isQuasiSeparated_preimage hU.isQuasiSeparated
  have h := isLocalizingOn_of_isCompact (M := M) hW hW'
  refine ⟨fun r s ↦ ?_, fun r t ht ↦ ?_⟩
  · have e : X.basicOpen (f.app U r) = f ⁻¹ᵁ Y.basicOpen r := (Scheme.preimage_basicOpen f r).symm
    let s' : Γ(M, f ⁻¹ᵁ Y.basicOpen r) := s
    obtain ⟨n, t, ht⟩ := h.exists_lift (f.app U r) (M.res e.le s')
    refine ⟨n, t, ?_⟩
    change M.res ((Opens.map f.base).monotone (Y.basicOpen_le r)) t =
      f.app (Y.basicOpen r) (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op r ^ n) • s'
    apply res_injective_of_le e.le e.ge
    rw [res_res, res_smul, map_pow, map_pow, ht]
    congr 2
    simp only [← ConcreteCategory.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE,
      Scheme.Hom.appLE_map]
  · have e : X.basicOpen (f.app U r) = f ⁻¹ᵁ Y.basicOpen r := (Scheme.preimage_basicOpen f r).symm
    let t' : Γ(M, f ⁻¹ᵁ U) := t
    obtain ⟨n, hn⟩ := h.exists_torsion (f.app U r) t' <| by
      have ht' : M.res ((Opens.map f.base).monotone (Y.basicOpen_le r)) t' = 0 := ht
      rw [← res_res ((Opens.map f.base).monotone (Y.basicOpen_le r)) e.le, ht']
      simp [res]
    exact ⟨n, by change f.app U (r ^ n) • t' = 0; rw [map_pow, hn]⟩

end AlgebraicGeometry.Scheme.Modules
