/-
The top class of a complex over `F₂[U]` whose reduction at `U = 0` has the homology of the sphere.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Canon.Lemmas.FloerAnalysis.ALG.MinusEquivalence
import Canon.Lemmas.FloerAnalysis.Grid.MinusTopClass
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws

/-!
# The normalisations of the Maslov grading at `U = 0` and over `F₂[U]`

Let `δ` be a differential on a finitely generated free module over `F₂[U]` that lowers the Maslov
grading by one.  If its reduction at `U = 0` has the homology of the sphere then every cycle of
positive grading is a boundary and there is a cycle of grading zero that is not one: this is the
normalisation that `HeegaardFloer.IsGrading` asks for.  Conversely that normalisation and a
one-dimensional homology at `U = 0` give the homology of the sphere, so the two normalisations
agree.

## Main results

* `FloerAnalysis.exists_eq_of_pos_of_isSphereHomology`,
  `FloerAnalysis.exists_topClass_of_isSphereHomology`.
* `FloerAnalysis.eq_zero_of_isSphereHomology_sub`,
  `FloerAnalysis.isSphereHomology_constantPart_of_topClass`.
-/

namespace FloerAnalysis

open HeegaardFloer Finsupp Module

variable {G : Type*} {M : G → ℤ}

/-- A map that lowers the grading by one commutes with taking homogeneous parts. -/
theorem map_filter_eq_filter_map {D : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (hD : ∀ x, ∀ y ∈ (D (single x 1)).support, M y = M x - 1) (e : ℤ) (w : G →₀ ZMod 2) :
    D (w.filter fun x => M x = e + 1) = (D w).filter fun x => M x = e := by
  induction w using Finsupp.induction_linear with
  | zero => rw [filter_zero, map_zero, filter_zero]
  | add u v hu hv => rw [filter_add, map_add, map_add, filter_add, hu, hv]
  | single x t =>
    rw [← smul_single_one, map_smul, filter_smul, filter_smul, map_smul]
    congr 1
    by_cases hx : M x = e + 1
    · rw [filter_single_of_pos (fun x => M x = e + 1) hx, (filter_eq_self_iff _ _).2]
      exact fun y hy => by have := hD x y (Finsupp.mem_support_iff.2 hy); omega
    · rw [filter_single_of_neg (fun x => M x = e + 1) hx, map_zero, eq_comm, filter_eq_zero_iff]
      intro y hy
      by_contra h
      have := hD x y (Finsupp.mem_support_iff.2 h)
      omega

variable {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
  (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
  (hM : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1))

include hM in
/-- The reduction at `U = 0` lowers the grading by one. -/
theorem maslov_constantPart_eq_sub_one (x y : G)
    (hy : y ∈ (constantPart δ (single x 1)).support) : M y = M x - 1 :=
  (maslov_eq_of_mem_support_constantPart (a := -1) (by simpa [← sub_eq_add_neg] using hM) hy).trans
    (sub_eq_add_neg _ _).symm

include hM in
/-- When the reduction has the homology of the sphere, its cycles on generators of one non-zero
grading are boundaries of chains on generators of the grading above. -/
theorem exists_constantPart_eq_of_isSphereHomology
    (h : IsKnotFilteredComplex.IsSphereHomology (constantPart δ) M) {e : ℤ} (he : e ≠ 0)
    {w : G →₀ ZMod 2} (hw : w ∈ supported (ZMod 2) (ZMod 2) {x | M x = e})
    (hcycle : constantPart δ w = 0) :
    ∃ u ∈ supported (ZMod 2) (ZMod 2) {x | M x = e + 1}, constantPart δ u = w := by
  classical
  have hD := maslov_constantPart_eq_sub_one hM
  obtain ⟨c, hc, -, hnot, hall⟩ := h
  have hwe : w.filter (fun x => M x = e) = w :=
    (filter_eq_self_iff _ _).2 fun x hx => (mem_supported _ _).1 hw (Finsupp.mem_support_iff.2 hx)
  rcases hall w hcycle with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine ⟨u.filter fun x => M x = e + 1, fun x hx => ?_, ?_⟩
    · exact (Finset.mem_filter.1 (support_filter (fun x => M x = e + 1) u ▸ hx)).2
    · rw [map_filter_eq_filter_map hD, hu, hwe]
  · refine absurd ⟨-(u.filter fun x => M x = 0 + 1), ?_⟩ hnot
    have h1 : w.filter (fun x => M x = 0) = 0 := (filter_eq_zero_iff _ _).2 fun x hx => by
      by_contra h
      exact he (((mem_supported _ _).1 hw (Finsupp.mem_support_iff.2 h)).symm.trans hx)
    have h2 : c.filter (fun x => M x = 0) = c :=
      (filter_eq_self_iff _ _).2 fun x hx => (mem_supported _ _).1 hc (Finsupp.mem_support_iff.2 hx)
    rw [map_neg, map_filter_eq_filter_map hD, hu, filter_sub, h1, h2, zero_sub, neg_neg]

variable [Finite G] (hd : δ ∘ₗ δ = 0)

include hM hd in
/-- **Cycles of positive grading are boundaries** when the reduction at `U = 0` has the homology
of the sphere. -/
theorem exists_eq_of_pos_of_isSphereHomology
    (h : IsKnotFilteredComplex.IsSphereHomology (constantPart δ) M) {e : ℤ} (he : 0 < e)
    {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)} (hc : c ∈ maslovPiece M e) (hcycle : δ c = 0) :
    ∃ b ∈ maslovPiece M (e + 1), δ b = c :=
  Grid.exists_preimage_of_pos (p := fun _ => False)
    (fun c => by rw [← LinearMap.comp_apply, hd, LinearMap.zero_apply,
      (filter_eq_zero_iff _ _).2 fun _ h => h.elim, smul_zero])
    (fun x => hM _ _ (single_mem_maslovPiece x))
    (fun c => (constantPart_constantTerms δ c).symm)
    (fun _ he _ hb hb' => exists_constantPart_eq_of_isSphereHomology hM h he.ne' hb hb') he hc
    hcycle

include hM hd in
/-- **A cycle of grading zero that is not a boundary** exists when the reduction at `U = 0` has
the homology of the sphere. -/
theorem exists_topClass_of_isSphereHomology
    (h : IsKnotFilteredComplex.IsSphereHomology (constantPart δ) M) :
    ∃ c ∈ maslovPiece M 0, δ c = 0 ∧ c ∉ LinearMap.range δ := by
  obtain ⟨w, hw, hwcycle, hnot, -⟩ := id h
  exact Grid.exists_top_class (p := fun _ => False)
    (fun c => by rw [← LinearMap.comp_apply, hd, LinearMap.zero_apply,
      (filter_eq_zero_iff _ _).2 fun _ h => h.elim, smul_zero])
    (fun x => hM _ _ (single_mem_maslovPiece x))
    (fun c => (constantPart_constantTerms δ c).symm)
    (fun _ he _ hb hb' => exists_constantPart_eq_of_isSphereHomology hM h he.ne' hb hb')
    hw hwcycle hnot

omit [Finite G] in
/-- The pieces of a shifted grading. -/
theorem maslovPiece_sub (a e : ℤ) :
    maslovPiece (l := 1) (fun x => M x - a) e = maslovPiece M (e + a) := by
  ext c
  simp only [MinusLaws.mem_maslovPiece_iff]
  exact forall_congr' fun x => forall₂_congr fun m _ => by omega

include hM hd in
/-- The grading in which the top class sits is the one in which the reduction has the homology
of the sphere. -/
theorem eq_zero_of_isSphereHomology_sub {a : ℤ}
    (h : IsKnotFilteredComplex.IsSphereHomology (constantPart δ) fun x => M x - a)
    (htop : ∃ c ∈ maslovPiece M 0, δ c = 0 ∧ c ∉ LinearMap.range δ)
    (hpos : ∀ e, 0 < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ) : a = 0 := by
  have hM' : ∀ e, ∀ c ∈ maslovPiece (fun x => M x - a) e,
      δ c ∈ maslovPiece (fun x => M x - a) (e - 1) := fun e c hc => by
    rw [maslovPiece_sub] at hc ⊢
    simpa [sub_add_eq_add_sub] using hM _ c hc
  obtain ⟨c₁, hc₁, hδ₁, hr₁⟩ := exists_topClass_of_isSphereHomology hM' hd h
  obtain ⟨c₀, hc₀, hδ₀, hr₀⟩ := htop
  rw [maslovPiece_sub, zero_add] at hc₁
  have h1 : a ≤ 0 := not_lt.1 fun ha => hr₁ (hpos a ha c₁ hc₁ hδ₁)
  by_contra hne
  obtain ⟨b, -, hb⟩ := exists_eq_of_pos_of_isSphereHomology hM' hd h (e := -a) (by omega)
    (c := c₀) (by rw [maslovPiece_sub, neg_add_cancel]; exact hc₀) hδ₀
  exact hr₀ ⟨b, hb⟩

include hM hd in
/-- **The two normalisations agree**: a one-dimensional homology at `U = 0` of a complex with its
top class in grading zero is the homology of the sphere. -/
theorem isSphereHomology_constantPart_of_topClass
    (h1 : finrank (ZMod 2) (differentialHomology (constantPart δ)) = 1)
    (htop : ∃ c ∈ maslovPiece M 0, δ c = 0 ∧ c ∉ LinearMap.range δ)
    (hpos : ∀ e, 0 < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ) :
    IsKnotFilteredComplex.IsSphereHomology (constantPart δ) M := by
  classical
  have hD := maslov_constantPart_eq_sub_one hM
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨⟨z, hz⟩, rfl⟩ := homologyMk_surjective _ v
  rw [Ne, homologyMk_eq_zero_iff] at hv0
  obtain ⟨a, ha⟩ : ∃ a, (z.filter fun x => M x = a) ∉ LinearMap.range (constantPart δ) := by
    by_contra hall
    push Not at hall
    refine hv0 ?_
    have hsum : z = ∑ a ∈ z.support.image M, z.filter fun x => M x = a :=
      Finsupp.ext fun x => by
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.filter_apply]
        rw [Finset.sum_ite_eq]
        split_ifs with hx
        · rfl
        · by_contra hne
          exact hx (Finset.mem_image_of_mem M (Finsupp.mem_support_iff.2 hne))
    show z ∈ _
    rw [hsum]
    exact Submodule.sum_mem _ fun a _ => hall a
  have hcycle : constantPart δ (z.filter fun x => M x = a) = 0 := by
    have := map_filter_eq_filter_map hD (a - 1) z
    rw [LinearMap.mem_ker.1 hz, sub_add_cancel] at this
    rw [this, filter_zero]
  have hsph : IsKnotFilteredComplex.IsSphereHomology (constantPart δ) fun x => M x - a := by
    refine ⟨z.filter fun x => M x = a, fun x hx => ?_, hcycle, ha, fun c' hc' => ?_⟩
    · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hx
      exact sub_eq_zero.2 hx.2
    · obtain ⟨s, hs⟩ := hv (homologyMk _ ⟨_, hcycle⟩)
      obtain ⟨t, ht⟩ := hv (homologyMk _ ⟨c', hc'⟩)
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl | rfl
      · rw [zero_smul] at ht
        exact Or.inl (homologyMk_eq_zero_iff.1 ht.symm)
      · rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) s with rfl | rfl
        · rw [zero_smul] at hs
          exact absurd (homologyMk_eq_zero_iff.1 hs.symm) ha
        · exact Or.inr (homologyMk_eq_iff.1 (ht.symm.trans hs))
  have h0 := eq_zero_of_isSphereHomology_sub hM hd hsph htop hpos
  simpa [h0] using hsph

end FloerAnalysis
