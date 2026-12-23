import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Cohomology
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.CocycleClass
import Canon.Lemmas.ClassicalLanglands.Mukai.Vanishing.Box
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# A vanishing theorem for exterior products

Let `P` be the product of quasi-compact separated schemes `X` and `Y` over a field. If `M` has no
global sections and `N` has no cohomology in degrees at most `n`, then `M ⊠ N` has no cohomology
in degree `n + 1`. This is the part of the Künneth formula used for line bundles on abelian
varieties.

## Main results

* `AlgebraicGeometry.Scheme.Modules.forall_openCohomology_exteriorTensor_eq_zero`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits TensorProduct

noncomputable section

/-- Over a field an element of a tensor product is in the image of `1 ⊗ f` if it is killed by
every functional killing the image of `f`. -/
theorem LinearMap.mem_range_lTensor_of_forall_functional {R : Type*} [CommRing R] (hR : IsField R)
    {Φ C C' : Type*} [AddCommGroup Φ] [Module R Φ] [AddCommGroup C] [Module R C] [AddCommGroup C']
    [Module R C'] (f : C →ₗ[R] C') (x : Φ ⊗[R] C')
    (h : ∀ l : C' →ₗ[R] R, l ∘ₗ f = 0 → l.lTensor Φ x = 0) :
    x ∈ LinearMap.range (f.lTensor Φ) := by
  let := hR.toField
  let ℬ := Module.Free.chooseBasis R (C' ⧸ LinearMap.range f)
  let π := (LinearMap.range f).mkQ
  refine ((lTensor_exact Φ (LinearMap.exact_map_mkQ_range f)
    (Submodule.mkQ_surjective _)) x).1 ((TensorProduct.equivFinsuppOfBasisRight ℬ).injective
      (Finsupp.ext fun i ↦ ?_))
  have key : ∀ y : Φ ⊗[R] (C' ⧸ LinearMap.range f), TensorProduct.equivFinsuppOfBasisRight ℬ y i =
      TensorProduct.rid R Φ ((ℬ.coord i).lTensor Φ y) := by
    intro y
    induction y with
    | zero => simp
    | tmul m c => simp
    | add y y' hy hy' => simp [hy, hy']
  rw [key, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    h (ℬ.coord i ∘ₗ π) (LinearMap.ext fun c ↦ ?_), map_zero, map_zero]
  · rfl
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, show π (f c) = 0 from
      (Submodule.Quotient.mk_eq_zero _).2 ⟨c, rfl⟩, map_zero, LinearMap.zero_apply]

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y S P : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S}

/-- On an open over an affine open of one factor the Čech terms of a product are acyclic. -/
lemma isAcyclicOn_cechComplex_preimageCover [IsAffine S] [Y.IsSeparated]
    (H : IsPullback p q a b) (G : P.Modules) [G.IsQuasicoherent] {E : X.Opens}
    (hE : IsAffineOpen E) {κ : Type} [LinearOrder κ] [Fintype κ] {V : κ → Y.Opens}
    (hV : ∀ j, IsAffineOpen (V j)) (k : ℕ) :
    ((cechComplex (preimageCover q V) G).X k).IsAcyclicOn (p ⁻¹ᵁ E) := by
  refine isAcyclicOn_pi fun s : FinsetComplex.Simplex κ k ↦ ?_
  have hF : IsAffineOpen (s.1.inf V) := isAffineOpen_finsetInf hV (Finset.card_pos.mp (by omega))
  let D := s.1.inf (preimageCover q V)
  have : IsAffine (s.1.inf V : Y.Opens) := hF
  have : IsAffineHom (s.1.inf V).ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) (s.1.inf V).ι (terminal.from Y) inferInstance inferInstance
  have : IsAffineHom D.ι := by
    rw [show D = q ⁻¹ᵁ s.1.inf V from inf_preimageCover q V s.1]
    exact MorphismProperty.of_isPullback (isPullback_morphismRestrict q (s.1.inf V)) inferInstance
  refine isAcyclicOn_pushforward_of_isAffineOpen D.ι _ ?_
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion D.ι, image_preimage_ι,
    show D = q ⁻¹ᵁ s.1.inf V from inf_preimageCover q V s.1, inf_comm]
  exact isAffineOpen_inf_preimage_of_isPullback H hE hF (isAffineOpen_top S) le_top le_top

variable {M : X.Modules} {N : Y.Modules} {κ : Type} [LinearOrder κ] [Fintype κ] {V : κ → Y.Opens}

/-- A Čech cocycle of degree zero is zero if there are no global sections. -/
lemma eq_zero_of_baseSectionsMap_d_zero (hV : ⨆ j, V j = ⊤)
    (h₀ : ∀ β : openCohomology (⊤ : Y.Opens) N 0, β = 0)
    (c : baseSectionsModule b ((cechComplex V N).X 0) ⊤)
    (hc : baseSectionsMap b ((cechComplex V N).d 0 1) ⊤ c = 0) : c = 0 := by
  have := (exact_cechAugmentation N hV).2
  obtain ⟨m, rfl⟩ := exists_app_eq_of_exact (exact_cechAugmentation N hV).1 ⊤ c hc
  have hm := h₀ (openCohomologyMk₀ m)
  rw [openCohomologyMk₀, Abelian.Ext.mk₀_eq_zero_iff,
    map_eq_zero_iff _ (freeOpenEquiv (⊤ : Y.Opens) N).symm.injective] at hm
  rw [hm]
  exact map_zero ((cechAugmentation V N).app ⊤).hom

/-- A Čech cocycle is a coboundary if the cohomology vanishes. -/
lemma exists_baseSectionsMap_d_eq [Y.IsSeparated] [N.IsQuasicoherent] (hV : ⨆ j, V j = ⊤)
    (haff : ∀ j, IsAffineOpen (V j)) {n : ℕ}
    (h : ∀ β : openCohomology (⊤ : Y.Opens) N (n + 1), β = 0)
    (c : baseSectionsModule b ((cechComplex V N).X (n + 1)) ⊤)
    (hc : baseSectionsMap b ((cechComplex V N).d (n + 1) (n + 1 + 1)) ⊤ c = 0) :
    ∃ t, baseSectionsMap b ((cechComplex V N).d n (n + 1)) ⊤ t = c := by
  have := (exact_cechAugmentation N hV).2
  refine (forall_openCohomology_eq_zero_iff (cechAugmentation V N) (cechAugmentation_comp_d V N)
    (exact_cechAugmentation N hV).1 (exact_cechComplex N hV) (fun k ↦ ?_) n).1 h c hc
  refine isAcyclicOn_pi fun s : FinsetComplex.Simplex κ k ↦ ?_
  have hs := isAffineOpen_finsetInf haff (Finset.card_pos.mp (by omega) : s.1.Nonempty)
  exact isAcyclicOn_extendOpen hs N (by simpa using hs)

variable [IsAffine S] [M.IsQuasicoherent] [N.IsQuasicoherent] [Y.IsSeparated]

/-- The low cohomology of an exterior product over an affine open of the first factor. -/
theorem forall_openCohomology_preimage_eq_zero (hS : IsField Γ(S, ⊤)) (H : IsPullback p q a b)
    (hV : ⨆ j, V j = ⊤) (haff : ∀ j, IsAffineOpen (V j)) {n : ℕ}
    (hN : ∀ j ≤ n, ∀ β : openCohomology (⊤ : Y.Opens) N j, β = 0) {E : X.Opens}
    (hE : IsAffineOpen E) {j : ℕ} (hj : j ≤ n)
    (α : openCohomology (p ⁻¹ᵁ E) (exteriorTensor p q M N) j) : α = 0 := by
  have : ((pullback p).obj M).IsQuasicoherent := isQuasicoherent_pullback_obj p M
  have : ((pullback q).obj N).IsQuasicoherent := isQuasicoherent_pullback_obj q N
  have : (exteriorTensor p q M N).IsQuasicoherent := isQuasicoherent_tensorObj _ _
  have hV' : ⨆ i, preimageCover q V i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hV]
    rfl
  let G := exteriorTensor p q M N
  have := (exact_cechAugmentation G hV').2
  have : Module.Flat Γ(S, ⊤) (baseSectionsModule a M E) := by
    let := hS.toField
    infer_instance
  cases j with
  | zero =>
    obtain ⟨s, rfl⟩ := exists_openCohomologyMk₀ α
    obtain ⟨x, hx⟩ := (bijective_boxCech (M := M) (N := N) H.w V H hE haff 0).2
      ((cechAugmentation (preimageCover q V) G).app _ s)
    have hd : (baseSectionsMap b ((cechComplex V N).d 0 1) ⊤).lTensor _ x = 0 := by
      refine (bijective_boxCech H.w V H hE haff 1).1 ?_
      rw [← boxCech_d, map_zero, hx]
      exact congr(($(cechAugmentation_comp_d (preimageCover q V) G)).app (p ⁻¹ᵁ E) s)
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap
      (M := baseSectionsModule a M E) _
      ((injective_iff_map_eq_zero _).2 (eq_zero_of_baseSectionsMap_d_zero (b := b) hV (hN 0 hj)))
    rw [hinj (hd.trans (map_zero _).symm), map_zero] at hx
    rw [app_injective_of_mono (cechAugmentation (preimageCover q V) G) _
      (hx.symm.trans (map_zero _).symm), openCohomologyMk₀, map_zero, Abelian.Ext.mk₀_zero]
  | succ j =>
    refine (forall_openCohomology_eq_zero_iff (cechAugmentation _ G)
      (cechAugmentation_comp_d _ G) (exact_cechAugmentation G hV').1 (exact_cechComplex G hV')
      (isAcyclicOn_cechComplex_preimageCover H G hE haff) j).2 (fun y hy ↦ ?_) α
    obtain ⟨x, rfl⟩ := (bijective_boxCech (M := M) (N := N) H.w V H hE haff (j + 1)).2 y
    have hd : (baseSectionsMap b ((cechComplex V N).d (j + 1) (j + 1 + 1)) ⊤).lTensor _ x = 0 := by
      refine (bijective_boxCech H.w V H hE haff (j + 1 + 1)).1 ?_
      rw [← boxCech_d, map_zero]
      exact hy
    have hex : Function.Exact (baseSectionsMap b ((cechComplex V N).d j (j + 1)) ⊤)
        (baseSectionsMap b ((cechComplex V N).d (j + 1) (j + 1 + 1)) ⊤) := fun c ↦
      ⟨exists_baseSectionsMap_d_eq hV haff (hN (j + 1) hj) c, by
        rintro ⟨t, rfl⟩
        exact congr(($((cechComplex V N).d_comp_d j (j + 1) (j + 1 + 1))).app ⊤ t)⟩
    obtain ⟨t, rfl⟩ := (Module.Flat.lTensor_exact (baseSectionsModule a M E) hex x).1 hd
    exact ⟨boxCech H.w M N E V j t, boxCech_d H.w V t⟩

omit [IsAffine S] [M.IsQuasicoherent] [N.IsQuasicoherent] [Y.IsSeparated] in
lemma res_rid_lTensor {C : Type*} [AddCommGroup C] [Module Γ(S, ⊤) C] (l : C →ₗ[Γ(S, ⊤)] Γ(S, ⊤))
    {E E' : X.Opens} (h : E' ≤ E) (u : baseSectionsModule a M E ⊗[Γ(S, ⊤)] C) :
    baseSectionsRes a M h (TensorProduct.rid _ _ (l.lTensor _ u)) =
      TensorProduct.rid _ _ (l.lTensor _ ((baseSectionsRes a M h).rTensor C u)) := by
  induction u with
  | zero => simp
  | tmul m c => simp
  | add x y hx hy => simp [hx, hy]

/-- **A part of the Künneth formula.** Over a field, if `M` has no global sections and `N` has no
cohomology in degrees at most `n`, then `M ⊠ N` has no cohomology in degree `n + 1`. -/
theorem forall_openCohomology_exteriorTensor_eq_zero [X.IsSeparated] [CompactSpace X]
    [CompactSpace Y] (hS : IsField Γ(S, ⊤)) (H : IsPullback p q a b) (hM : ∀ m : Γ(M, ⊤), m = 0)
    {n : ℕ} (hN : ∀ j ≤ n, ∀ β : openCohomology (⊤ : Y.Opens) N j, β = 0)
    (α : openCohomology (⊤ : P.Opens) (exteriorTensor p q M N) (n + 1)) : α = 0 := by
  obtain ⟨r, V, haff, hV⟩ := exists_finite_affine_cover Y
  obtain ⟨l, U, hUa, hU⟩ := exists_finite_affine_cover X
  have : ((pullback p).obj M).IsQuasicoherent := isQuasicoherent_pullback_obj p M
  have : ((pullback q).obj N).IsQuasicoherent := isQuasicoherent_pullback_obj q N
  have : (exteriorTensor p q M N).IsQuasicoherent := isQuasicoherent_tensorObj _ _
  have hV' : ⨆ i, preimageCover q V i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hV]
    rfl
  let G := exteriorTensor p q M N
  have := (exact_cechAugmentation G hV').2
  let W := fun i ↦ p ⁻¹ᵁ U i
  have hsup : (Finset.univ : Finset (Fin l)).sup W = ⊤ := by
    rw [Finset.sup_univ_eq_iSup]
    change ⨆ i, p ⁻¹ᵁ U i = ⊤
    rw [← Scheme.Hom.preimage_iSup, hU]
    rfl
  suffices ∀ D : P.Opens, D = (Finset.univ : Finset (Fin l)).sup W →
      ∀ α : openCohomology D G (n + 1), α = 0 from this ⊤ hsup.symm α
  rintro D rfl β
  have hK := exact_cechComplex (U := preimageCover q V) G hV'
  let ε := cechAugmentation (preimageCover q V) G
  have hε := (exact_cechAugmentation (U := preimageCover q V) G hV').1
  have hw := cechAugmentation_comp_d (preimageCover q V) G
  let K := cechComplex (preimageCover q V) G
  let ι₁ := kernel.ι (K.d (n + 1) (n + 1 + 1))
  let dN := baseSectionsMap b ((cechComplex V N).d n (n + 1)) ⊤
  have hac {E : X.Opens} (hE : IsAffineOpen E) :=
    isAcyclicOn_cechComplex_preimageCover H G hE haff
  choose z hz using fun i ↦ cycleClass_surjective hK ε hw hε (hac (hUa i)) (n + 1)
    (openCohomologyRes (Finset.le_sup (f := W) (Finset.mem_univ i)) β)
  choose u hu using fun i ↦ (bijective_boxCech (M := M) (N := N) H.w V H (hUa i) haff (n + 1)).2
    (ι₁.app (W i) (z i))
  have hover (i i' : Fin l) : ∃ v, dN.lTensor _ v =
      (baseSectionsRes a M (inf_le_left : U i ⊓ U i' ≤ U i)).rTensor _ (u i) -
        (baseSectionsRes a M (inf_le_right : U i ⊓ U i' ≤ U i')).rTensor _ (u i') := by
    have hE : IsAffineOpen (U i ⊓ U i') := (hUa i).inf (hUa i')
    let h₁ : p ⁻¹ᵁ (U i ⊓ U i') ≤ W i := p.preimage_mono inf_le_left
    let h₂ : p ⁻¹ᵁ (U i ⊓ U i') ≤ W i' := p.preimage_mono inf_le_right
    have hcl : cycleClass hK ε hw hε
        (Modules.res _ h₁ (z i) - Modules.res _ h₂ (z i')) = 0 := by
      rw [map_sub, cycleClass_res, cycleClass_res, hz, hz, openCohomologyRes_res,
        openCohomologyRes_res, sub_self]
    obtain ⟨t, ht⟩ := exists_eq_d_of_cycleClass_eq_zero hK ε hw hε (hac hE) _ hcl
    obtain ⟨v, rfl⟩ := (bijective_boxCech (M := M) (N := N) H.w V H hE haff n).2 t
    refine ⟨v, (bijective_boxCech H.w V H hE haff (n + 1)).1 ?_⟩
    rw [← boxCech_d, map_sub, ← boxCech_res, ← boxCech_res, hu, hu]
    refine ht.trans ((map_sub _ _ _).trans ?_)
    exact congrArg₂ (· - ·) (res_app ι₁ h₁ (z i)).symm (res_app ι₁ h₂ (z i')).symm
  have hzero (i : Fin l) : openCohomologyRes (Finset.le_sup (f := W) (Finset.mem_univ i)) β = 0 := by
    have hmem : u i ∈ LinearMap.range (dN.lTensor (baseSectionsModule a M (U i))) := by
      refine LinearMap.mem_range_lTensor_of_forall_functional hS dN (u i) fun φ hφ ↦ ?_
      refine (TensorProduct.rid _ _).injective ?_
      rw [map_zero]
      let m : ∀ j, baseSectionsModule a M (U j) := fun j ↦
        TensorProduct.rid _ _ (φ.lTensor _ (u j))
      have hm (j j' : Fin l) : baseSectionsRes a M (inf_le_left : U j ⊓ U j' ≤ U j) (m j) =
          baseSectionsRes a M (inf_le_right : U j ⊓ U j' ≤ U j') (m j') := by
        obtain ⟨v, hv⟩ := hover j j'
        rw [res_rid_lTensor, res_rid_lTensor, ← sub_eq_zero, ← map_sub, ← map_sub, ← hv,
          ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hφ, LinearMap.lTensor_zero,
          LinearMap.zero_apply, map_zero]
      let F : TopCat.Sheaf Ab X := ⟨_, M.isSheaf⟩
      obtain ⟨g, hg, -⟩ := F.existsUnique_gluing' U ⊤ (fun j ↦ homOfLE le_top) hU.ge
        (fun j ↦ (m j : Γ(M, U j))) (fun j j' ↦ hm j j')
      rw [hM g] at hg
      exact (hg i).symm.trans (map_zero _)
    obtain ⟨v, hv⟩ := hmem
    rw [← hz]
    refine cycleClass_eq_zero_of_eq_d hK ε hw hε (z i) (boxCech H.w M N (U i) V n v) ?_
    refine (boxCech_d H.w V v).trans ?_
    rw [hv]
    exact hu i
  refine eq_zero_of_forall_res_finset_sup_eq_zero (P := fun D ↦ ∃ E, IsAffineOpen E ∧ p ⁻¹ᵁ E = D)
    ?_ (N := n + 1) ?_ W (fun i ↦ ⟨U i, hUa i, rfl⟩) Finset.univ le_rfl β fun i _ ↦ hzero i
  · rintro _ _ ⟨E, hE, rfl⟩ ⟨E', hE', rfl⟩
    exact ⟨E ⊓ E', hE.inf hE', rfl⟩
  · rintro _ ⟨E, hE, rfl⟩ j hj γ
    exact forall_openCohomology_preimage_eq_zero hS H hV haff hN hE (Nat.lt_succ_iff.1 hj) γ

end AlgebraicGeometry.Scheme.Modules
