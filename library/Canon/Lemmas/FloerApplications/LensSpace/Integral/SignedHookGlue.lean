/-
Lemmas only: two maps onto the column and the row of a hook glue to an isomorphism over any ring.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.StaircaseField
import Canon.Lemmas.FloerAnalysis.HS.Triangular

/-!
# A class and a hook over any ring

The hook of `s` has one basis element over each generator `g`, at the place `min 0 (s - A g)`.
Two maps from the span of a class, one to the generators with `A g ≤ s` that commutes with the
differential of the column `i = 0` and one to those with `s ≤ A g` that commutes with that of the
row `j = s`, which agree at the corner and are triangular with units on the diagonal, glue to an
isomorphism of the class with the hook that commutes with the differentials.  This is
`FloerAnalysis.Surgery.nonempty_classHomology_equiv_hook_of_twoMaps` with signs.  Over a field it
carries the block of the class to that of the hook.

## Main results

* `FarFloer.LensSpace.bijective_of_acyclic_of_isUnit`: triangular maps with units on the diagonal.
* `FarFloer.LensSpace.exists_equiv_hook_of_twoMaps`: the isomorphism with the hook.
* `FarFloer.LensSpace.exists_equiv_cast`, `FarFloer.LensSpace.exists_intertwine_hook`: over a
  field, a map of spans that carries the block of the class to that of the hook.
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module FloerAnalysis

variable {R : Type*} [CommRing R] {ι G : Type*} [Finite G]

omit [Finite G] in
/-- A map with units on the diagonal and no cycle off it is bijective. -/
theorem bijective_of_acyclic_of_isUnit [Finite ι] (e : ι ≃ G) (F : (ι →₀ R) →ₗ[R] (G →₀ R))
    (diag : ∀ x, IsUnit (F (single x 1) (e x)))
    (acyclic : ∀ x, ¬ Relation.TransGen (fun x y => x ≠ y ∧ F (single x 1) (e y) ≠ 0) x x) :
    Function.Bijective F := by
  choose u hu using diag
  let S : (ι →₀ R) →ₗ[R] (ι →₀ R) := linearCombination R fun x => single x (↑(u x)⁻¹ : R)
  let S' : (ι →₀ R) →ₗ[R] (ι →₀ R) := linearCombination R fun x => single x (u x : R)
  have hS : ∀ x, S (single x 1) = (↑(u x)⁻¹ : R) • single x 1 := fun x => by
    simp [S]
  have hb : Function.Bijective (F ∘ₗ S) := by
    refine HS.bijective_of_acyclic e (F ∘ₗ S) (fun x => ?_) fun x h => acyclic x
      (Relation.TransGen.mono (fun a b hab => ⟨hab.1, fun h0 => hab.2 ?_⟩) _ _ h)
    · rw [LinearMap.comp_apply, hS, map_smul, Finsupp.smul_apply, ← hu, smul_eq_mul,
        Units.inv_mul]
    · rw [LinearMap.comp_apply, hS, map_smul, Finsupp.smul_apply, h0, smul_zero]
  have h1 : S ∘ₗ S' = LinearMap.id := Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
    simp [S, S']
  have h2 : S' ∘ₗ S = LinearMap.id := Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
    simp [S, S']
  have hS' : Function.Bijective S' :=
    ⟨Function.LeftInverse.injective (g := S) fun v => LinearMap.congr_fun h1 v,
      Function.RightInverse.surjective (g := S) fun v => LinearMap.congr_fun h2 v⟩
  have key : (F : (ι →₀ R) → G →₀ R) = (F ∘ₗ S) ∘ S' := funext fun v =>
    congrArg F (LinearMap.congr_fun h1 v).symm
  rw [key]
  exact hb.comp hS'

variable {D : (G × ℤ →₀ R) →ₗ[R] (G × ℤ →₀ R)} {A : G → ℤ} {s : ℤ}
  {δ : (ι →₀ R) →ₗ[R] (ι →₀ R)}

omit [Finite G] in
/-- The coefficient of an image at a basis element depends only on those at the basis elements
that reach it. -/
theorem apply_eq_of_eq_on_sources {q : G × ℤ} {v w : G × ℤ →₀ R}
    (h : ∀ p, D (single p 1) q ≠ 0 → v p = w p) : D v q = D w q := by
  rw [← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub, ← sum_single (v - w), map_finsuppSum,
    Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  show D (single p ((v - w) p)) q = 0
  rw [← smul_single_one p, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_contra hne
  refine mem_support_iff.1 hp ?_
  rw [Finsupp.sub_apply, h p (right_ne_zero_of_mul hne), sub_self]

omit [Finite G] in
/-- A map with the entries of `D` between the places of the hook is `D` read at these places. -/
theorem apply_hook_map {H : (G →₀ R) →ₗ[R] (G →₀ R)}
    (hH : ∀ x y, H (single x 1) y =
      D (single (x, min 0 (s - A x)) 1) (y, min 0 (s - A y))) (v : G →₀ R) (g : G) :
    H v g = D (mapDomain (fun y => (y, min 0 (s - A y))) v) (g, min 0 (s - A g)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, mapDomain_add, Finsupp.add_apply, hu, hv]
  | single x t =>
    rw [mapDomain_single, ← smul_single_one x t, ← smul_single_one (x, min 0 (s - A x)) t,
      map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hH]

/-- **Two maps glue to an isomorphism with a hook** over any ring: `H` has the entries of `D`
between the places of the hook. -/
theorem exists_equiv_hook_of_twoMaps (e : ι ≃ G) (H : (G →₀ R) →ₗ[R] (G →₀ R))
    (hH : ∀ x y, H (single x 1) y =
      D (single (x, min 0 (s - A x)) 1) (y, min 0 (s - A y)))
    (Pw Pz : (ι →₀ R) →ₗ[R] (G →₀ R))
    (fil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
    (hw : ∀ x g, Pw (single x 1) g ≠ 0 → A g ≤ s) (hz : ∀ x g, Pz (single x 1) g ≠ 0 → s ≤ A g)
    (agree : ∀ x g, A g = s → Pw (single x 1) g = Pz (single x 1) g)
    (diag : ∀ x,
      IsUnit (if A (e x) ≤ s then Pw (single x 1) (e x) else Pz (single x 1) (e x)))
    {Rel : ι → ι → Prop}
    (offDiag : ∀ x y, x ≠ y →
      (if A (e y) ≤ s then Pw (single x 1) (e y) else Pz (single x 1) (e y)) ≠ 0 → Rel x y)
    (acyclic : ∀ x, ¬ Relation.TransGen Rel x x)
    (column : ∀ x g, A g ≤ s →
      D (mapDomain (fun y => (y, (0 : ℤ))) (Pw (single x 1))) (g, 0) = Pw (δ (single x 1)) g)
    (row : ∀ x g, s < A g →
      D (mapDomain (fun y => (y, s - A y)) (Pz (single x 1))) (g, s - A g) =
        Pz (δ (single x 1)) g) :
    ∃ E : (ι →₀ R) ≃ₗ[R] (G →₀ R), ∀ v, E (δ v) = H (E v) := by
  classical
  have : Finite ι := Finite.of_equiv G e.symm
  let pos : G → G × ℤ := fun y => (y, min 0 (s - A y))
  have hpos : Function.Injective pos := fun y y' h => (Prod.ext_iff.1 h).1
  have hHD : ∀ v g, H v g = D (mapDomain pos v) (pos g) := apply_hook_map hH
  let P : (ι →₀ R) →ₗ[R] (G →₀ R) :=
    linearCombination R fun x =>
      (Pw (single x 1)).filter (fun y => A y ≤ s) + (Pz (single x 1)).filter fun y => ¬ A y ≤ s
  have hP : ∀ v y, P v y = if A y ≤ s then Pw v y else Pz v y := fun v y => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]; split_ifs <;> rfl
    | single x t =>
      rw [← smul_single_one, map_smul, map_smul, map_smul]
      simp only [P, linearCombination_single, one_smul, Finsupp.smul_apply, Finsupp.add_apply,
        Finsupp.filter_apply]
      split_ifs <;> simp
  have hbij : Function.Bijective P := bijective_of_acyclic_of_isUnit e P
    (fun x => by rw [hP]; exact diag x) fun x h => acyclic x
      (Relation.TransGen.mono (fun a b hab => offDiag a b hab.1 (by rw [← hP]; exact hab.2)) _ _ h)
  have hout : ∀ (v : G →₀ R) (q : G × ℤ), q.2 ≠ min 0 (s - A q.1) → mapDomain pos v q = 0 :=
    fun v q hq => mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ => hq (by rw [← hy])
  have hchain : P ∘ₗ δ = H ∘ₗ P := Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
      Finsupp.ext fun g => by
    simp only [LinearMap.comp_apply, lsingle_apply, hP, hHD]
    by_cases hg : A g ≤ s
    · rw [if_pos hg, show pos g = (g, 0) from Prod.ext rfl (by simp only [pos]; omega),
        ← column x g hg]
      refine apply_eq_of_eq_on_sources fun p hp => ?_
      obtain ⟨y, b⟩ := p
      have := (fil _ _ hp).1
      by_cases hb : b = 0
      · subst hb
        rw [mapDomain_apply (fun y y' h => (Prod.ext_iff.1 h).1)]
        by_cases hy : A y ≤ s
        · rw [show ((y, 0) : G × ℤ) = pos y from Prod.ext rfl (by simp only [pos]; omega),
            mapDomain_apply hpos, hP, if_pos hy]
        · rw [hout _ (y, _) (by simp only; omega)]
          by_contra hne
          exact hy (hw x y hne)
      · rw [hout _ (y, b) (by simp only at this ⊢; omega),
          mapDomain_of_notMem_range _ _ fun ⟨y', hy'⟩ => hb (Prod.ext_iff.1 hy').2.symm]
    · rw [if_neg hg, show pos g = (g, s - A g) from Prod.ext rfl (by simp only [pos]; omega),
        ← row x g (not_le.1 hg)]
      refine apply_eq_of_eq_on_sources fun p hp => ?_
      obtain ⟨y, b⟩ := p
      have := (fil _ _ hp).2
      simp only [sub_add_cancel] at this
      by_cases hb : b = s - A y
      · subst hb
        rw [mapDomain_apply (fun y y' h => (Prod.ext_iff.1 h).1)]
        by_cases hy : s ≤ A y
        · rw [show ((y, s - A y) : G × ℤ) = pos y from Prod.ext rfl (by simp only [pos]; omega),
            mapDomain_apply hpos, hP]
          split_ifs with hy'
          · exact (agree x y (le_antisymm hy' hy)).symm
          · rfl
        · rw [hout _ (y, _) (by simp only; omega)]
          by_contra hne
          exact hy (hz x y hne)
      · rw [hout _ (y, b) (by simp only; omega),
          mapDomain_of_notMem_range _ _ fun ⟨y', hy'⟩ => hb (by
            obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy'
            simp only at h1 h2
            rw [← h2, h1])]
  exact ⟨LinearEquiv.ofBijective P hbij, fun v => LinearMap.congr_fun hchain v⟩

omit [Finite G] in
/-- An isomorphism of integral complexes gives one of the complexes with the entries cast into
any ring. -/
theorem exists_equiv_cast {δ : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)} {H : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)}
    (E : (ι →₀ ℤ) ≃ₗ[ℤ] (G →₀ ℤ)) (hE : ∀ v, E (δ v) = H (E v))
    (δ' : (ι →₀ R) →ₗ[R] (ι →₀ R)) (H' : (G →₀ R) →ₗ[R] (G →₀ R))
    (hδ' : ∀ x y, δ' (single x 1) y = (δ (single x 1) y : R))
    (hH' : ∀ x y, H' (single x 1) y = (H (single x 1) y : R)) :
    ∃ E' : (ι →₀ R) ≃ₗ[R] (G →₀ R), ∀ v, E' (δ' v) = H' (E' v) := by
  let cι : (ι →₀ ℤ) →+ (ι →₀ R) := mapRange.addMonoidHom (Int.castAddHom R)
  let cG : (G →₀ ℤ) →+ (G →₀ R) := mapRange.addMonoidHom (Int.castAddHom R)
  let F : (ι →₀ R) →ₗ[R] (G →₀ R) := linearCombination R fun x => cG (E (single x 1))
  let F' : (G →₀ R) →ₗ[R] (ι →₀ R) := linearCombination R fun y => cι (E.symm (single y 1))
  have hF : ∀ v, F (cι v) = cG (E v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single x c =>
      rw [← smul_single_one x c, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      simp [F, cι]
  have hF' : ∀ v, F' (cG v) = cι (E.symm v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single x c =>
      rw [← smul_single_one x c, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      simp [F', cG]
  have h1 : ∀ x, cι (single x 1) = single x 1 := fun x => by simp [cι]
  have h2 : ∀ y, cG (single y 1) = single y 1 := fun y => by simp [cG]
  have e1 : F' ∘ₗ F = LinearMap.id := Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.id_apply]
    rw [← h1, hF, hF', LinearEquiv.symm_apply_apply]
  have e2 : F ∘ₗ F' = LinearMap.id := Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.id_apply]
    rw [← h2, hF', hF, LinearEquiv.apply_symm_apply]
  have hδc : ∀ v, δ' (cι v) = cι (δ v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single x c =>
      rw [← smul_single_one x c, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h1]
      congr 1
      exact Finsupp.ext fun y => by simp [cι, hδ']
  have hHc : ∀ v, H' (cG v) = cG (H v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single x c =>
      rw [← smul_single_one x c, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h2]
      congr 1
      exact Finsupp.ext fun y => by simp [cG, hH']
  have key : F ∘ₗ δ' = H' ∘ₗ F := Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, lsingle_apply]
    rw [← h1, hδc, hF, hF, hE, hHc]
  exact ⟨LinearEquiv.ofLinearMap F F' e2 e1, fun v => LinearMap.congr_fun key v⟩

open KnotFloer in
omit [Finite G] in
/-- **The span of a class goes onto the span of the hook**: an isomorphism of the class with the
hook over a field gives a map of spans that carries the one block to the other. -/
theorem exists_intertwine_hook {k X : Type*} [Field k] {D : (G × ℤ →₀ k) →ₗ[k] (G × ℤ →₀ k)}
    {d : (X →₀ k) →ₗ[k] (X →₀ k)} {P : Set X} (δ : (P →₀ k) →ₗ[k] (P →₀ k))
    (hδ : ∀ x y : P, δ (single x 1) y = d (single (x : X) 1) y)
    (H : (G →₀ k) →ₗ[k] (G →₀ k))
    (hH : ∀ x y, H (single x 1) y =
      D (single (x, min 0 (s - A x)) 1) (y, min 0 (s - A y)))
    (E : (P →₀ k) ≃ₗ[k] (G →₀ k)) (hE : ∀ v, E (δ v) = H (E v)) :
    ∃ Ψ : (X →₀ k) →ₗ[k] (G × ℤ →₀ k),
      (supported k k P).map Ψ =
        supported k k (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0}) ∧
      Disjoint (supported k k P) (LinearMap.ker Ψ) ∧
      ∀ v ∈ supported k k P,
        blockMap D (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0}) (Ψ v) =
        Ψ (blockMap d P v) := by
  classical
  set Q : Set (G × ℤ) := regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} with hQ
  let pos : G → G × ℤ := fun y => (y, min 0 (s - A y))
  have hpos : Function.Injective pos := fun y y' h => (Prod.ext_iff.1 h).1
  have hposQ : ∀ g, pos g ∈ Q := fun g => by
    show max (min 0 (s - A g)) (min 0 (s - A g) + A g - s) = 0
    omega
  have hQpos : ∀ q ∈ Q, pos q.1 = q := fun q hq => Prod.ext rfl (by
    have h : max q.2 (q.2 + A q.1 - s) = 0 := hq
    show min 0 (s - A q.1) = q.2
    omega)
  let res : (X →₀ k) →ₗ[k] (P →₀ k) := lsubtypeDomain P
  let Ψ : (X →₀ k) →ₗ[k] (G × ℤ →₀ k) :=
    lmapDomain k k pos ∘ₗ E.toLinearMap ∘ₗ res
  let inc : (P →₀ k) →ₗ[k] (X →₀ k) := lmapDomain k k Subtype.val
  have hinc : ∀ w : P →₀ k, res (inc w) = w := fun w => Finsupp.ext fun x =>
    mapDomain_apply Subtype.val_injective w x
  have hmem : ∀ w : P →₀ k, inc w ∈ supported k k P := fun w => (mem_supported' k _).2 fun x hx =>
    mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ => hx (hy ▸ y.2)
  have hsub : ∀ v ∈ supported k k P, inc (res v) = v := fun v hv =>
    Finsupp.ext fun x => by
      by_cases hx : x ∈ P
      · exact mapDomain_apply Subtype.val_injective _ (⟨x, hx⟩ : P)
      · rw [(mem_supported' k v).1 hv x hx, (mem_supported' k _).1 (hmem _) x hx]
  have hΨ : ∀ w : P →₀ k, Ψ (inc w) = mapDomain pos (E w) := fun w => by simp [Ψ, hinc]
  refine ⟨Ψ, le_antisymm ?_ ?_, ?_, fun v hv => ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact (mem_supported' k _).2 fun q hq =>
      mapDomain_of_notMem_range _ _ fun ⟨g, hg⟩ => hq (hg ▸ hposQ g)
  · intro u hu
    refine ⟨inc (E.symm (comapDomain pos u hpos.injOn)), hmem _, ?_⟩
    rw [hΨ, LinearEquiv.apply_symm_apply]
    refine Finsupp.ext fun q => ?_
    by_cases hq : q ∈ Q
    · rw [← hQpos q hq, mapDomain_apply hpos, comapDomain_apply]
    · rw [(mem_supported' k u).1 hu q hq,
        mapDomain_of_notMem_range _ _ fun ⟨g, hg⟩ => hq (hg ▸ hposQ g)]
  · refine Submodule.disjoint_def.2 fun v hv hv0 => ?_
    rw [LinearMap.mem_ker, ← hsub v hv, hΨ] at hv0
    rw [← hsub v hv,
      E.map_eq_zero_iff.1 (mapDomain_injective hpos (hv0.trans mapDomain_zero.symm)),
      map_zero]
  · have hblock : blockMap d P (inc (res v)) = inc (δ (res v)) := by
      refine LinearMap.congr_fun (f := blockMap d P ∘ₗ inc) (g := inc ∘ₗ δ)
        (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)) _
      simp only [LinearMap.comp_apply, lsingle_apply, inc, lmapDomain_apply, mapDomain_single,
        blockMap, coordProj_single, if_pos x.2, coordProj_apply]
      split_ifs with hy
      · exact (hδ x ⟨y, hy⟩).symm.trans
          (mapDomain_apply Subtype.val_injective (δ (single x 1)) ⟨y, hy⟩).symm
      · exact (mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => hy (hz ▸ z.2)).symm
    rw [← hsub v hv, hblock, hΨ, hΨ, hE]
    refine Finsupp.ext fun q => ?_
    have hu : coordProj k Q (mapDomain pos (E (res v))) =
        mapDomain pos (E (res v)) := Finsupp.ext fun i => by
      rw [coordProj_apply]
      split_ifs with hi
      · rfl
      · exact (mapDomain_of_notMem_range _ _ fun ⟨g, hg⟩ => hi (hg ▸ hposQ g)).symm
    simp only [blockMap, LinearMap.comp_apply, hu, coordProj_apply]
    split_ifs with hq
    · rw [← hQpos q hq, mapDomain_apply hpos]
      exact (apply_hook_map hH _ _).symm
    · exact (mapDomain_of_notMem_range _ _ fun ⟨g, hg⟩ => hq (hg ▸ hposQ g)).symm

end FarFloer.LensSpace

end
