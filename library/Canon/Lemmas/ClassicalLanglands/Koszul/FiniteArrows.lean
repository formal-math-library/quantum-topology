import Canon.Lemmas.CategoryTheory.SameArrows
import Canon.Lemmas.ClassicalLanglands.Koszul.FiniteAt
import Canon.Lemmas.ClassicalLanglands.Koszul.FreeObject
import Canon.Lemmas.ClassicalLanglands.Koszul.TotalCohomology
import Canon.Lemmas.ClassicalLanglands.Koszul.TotalQuotient
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Finitely generated arrows from a Koszul complex

Let the cohomology modules of a complex have Koszul cohomology in one degree only.  Then the arrows
of one degree from the Koszul complex are the Koszul cohomology of one cohomology module.  So they
are finitely generated, over maps that act on the complex, if this is.

## Main results

* `Koszul.IsFiniteAt.of_bijective`: isomorphic modules.
* `Koszul.hasFiniteArrows_singleFunctor`: modules.
* `Koszul.hasFiniteArrows_freeObject`: complexes.
-/

noncomputable section

universe w u

open CategoryTheory DerivedCategory Pretriangulated Triangulated
open ComplexShape (embeddingDownNat)
open SatakeTheory.CoarseFunctor.Spencer

namespace Koszul

variable {n : ℕ} {D : Type u} [Ring D] (v : Fin n → D) (hv : ∀ i j, Commute (v i) (v j))

/-- Isomorphic modules. -/
theorem IsFiniteAt.of_bijective {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : Fin n → Module.End R M} {f' : Fin n → Module.End R N}
    {K : Type*} {ν : K → M → M} {ν' : K → N → N} {s : Finset (Fin n)} {p : ℕ}
    (h : IsFiniteAt ν f s p) {g : M →ₗ[R] N} (hg : Function.Bijective g)
    (hff' : ∀ j ∈ s, f' j ∘ₗ g = g ∘ₗ f j) (hν : ∀ a x, g (ν a x) = ν' a (g x)) :
    IsFiniteAt ν' f' s p := by
  obtain ⟨m, z, hz, h⟩ := h
  have h1 (a : Finset (Fin n) → M) {t : Finset (Fin n)} (ht : t ⊆ s) :
      g (deriv f a t) = deriv f' (g ∘ a) t := map_deriv (fun j hj => hff' j (ht hj)) a
  refine ⟨m, fun l => g ∘ z l, fun l t ht => ⟨fun h => ?_, ?_⟩, fun a ha ha' => ?_⟩
  · exact (congrArg g ((hz l t ht).1 h)).trans (map_zero g)
  · rw [← h1 _ ht, (hz l t ht).2, map_zero]
  · obtain ⟨a, rfl⟩ : ∃ b, g ∘ b = a :=
      ⟨fun t => (hg.2 (a t)).choose, funext fun t => (hg.2 (a t)).choose_spec⟩
    obtain ⟨r, c, hc⟩ := h a (fun t ht htp => hg.1 ((ha t ht htp).trans (map_zero g).symm))
      fun t ht => hg.1 (by rw [h1 a ht, ha' t ht, map_zero])
    refine ⟨r, g ∘ c, fun t ht => ?_⟩
    rw [Function.comp_apply, hc t ht, map_add, map_sum, h1 c ht]
    simp only [hν, Function.comp_apply]

section Module

variable {M : ModuleCat.{u} D}

/-- The differential of the maps of a cochain. -/
theorem d_toFamily (a : Finset (Fin n) → M) (p : ℕ) :
    (freeComplex v hv).d p (p - 1) ≫ toFamily v hv a (p - 1) =
      toFamily v hv (deriv (fun j => Module.toModuleEnd ℤ M (v j)) a) p := by
  have h := congrFun (familyDiff_toFamily v hv (0 : M ⟶ M) a) p
  rw [familyDiff_apply, Limits.comp_zero, smul_zero, add_zero] at h
  refine h.trans (congrArg (toFamily v hv · p) (funext fun t => ?_))
  rw [total_apply]
  exact (congrArg _ (smul_zero _)).trans (add_zero _)

variable [HasDerivedCategory.{w} (ModuleCat.{u} D)]

/-- Arrows of degree `p` to a module in degree zero. -/
private theorem hasFiniteArrows_shift {K : Type*} {ν : K → (M ⟶ M)} {p : ℕ}
    (h : IsFiniteAt (fun a => (ν a).hom) (fun j => Module.toModuleEnd ℤ M (v j)) Finset.univ p) :
    HasFiniteArrows (freeObject v hv) fun a => ((singleFunctor _ 0).map (ν a))⟦(p : ℤ)⟧' := by
  obtain ⟨m, z, hz, h⟩ := h
  let X := (freeComplex v hv).extend embeddingDownNat
  let δ := deriv fun j => Module.toModuleEnd ℤ M (v j)
  have hi (p : ℕ) : embeddingDownNat.f p = -p := by simp
  have hi' : embeddingDownNat.f (p + 1) = -p - 1 := by simp; ring
  let e : X.X (-p) ≅ (freeComplex v hv).X p := (freeComplex v hv).extendXIso _ (hi p)
  let F (a : Finset (Fin n) → M) : X.X (-p) ⟶ M := e.hom ≫ toFamily v hv a p
  have hF (a : Finset (Fin n) → M) : X.d (-p - 1) (-p) ≫ F a =
      ((freeComplex v hv).extendXIso _ hi').hom ≫ toFamily v hv (δ a) (p + 1) := by
    rw [HomologicalComplex.extend_d_eq _ _ hi' (hi p), Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact congrArg _ (d_toFamily v hv a (p + 1))
  refine ⟨m, exists_arrow_span (X := X) ν (neg_add_cancel (p : ℤ)) (z := fun l => F (z l))
    (fun l => ?_) fun f hf => ?_⟩
  · have h1 : δ (z l) = 0 := funext fun t => (hz l t t.subset_univ).2
    rw [hF, h1, toFamily_zero]
    exact Limits.comp_zero
  · obtain ⟨a, ha⟩ := (bijective_toFamily v hv (K := M)).2 (Function.update 0 p (e.inv ≫ f))
    have h1 : F a = f := by
      simp [F, ha]
    have h2 : δ a = 0 := (bijective_toFamily v hv).1 (funext fun q => by
      rw [toFamily_zero]
      refine (d_toFamily v hv a q).symm.trans ?_
      obtain hq | hq := eq_or_ne (q - 1) p
      · obtain rfl | hq := q.eq_zero_or_pos
        · rw [HomologicalComplex.shape _ _ _ (by simp)]
          exact Limits.zero_comp
        · obtain rfl : q = p + 1 := by omega
          refine (d_toFamily v hv a (p + 1)).trans ?_
          rw [← cancel_epi ((freeComplex v hv).extendXIso _ hi').hom, ← hF, h1, hf]
          exact Limits.comp_zero.symm
      · rw [ha, Function.update_of_ne hq]
        exact Limits.comp_zero)
    have h3 (t : Finset (Fin n)) (ht : t.card ≠ p) : a t = 0 := by
      have h4 : Pi.single tᶜ (1 : D) ∈ chains n D t.card := mem_chains.2 fun u hu =>
        Pi.single_eq_of_ne (fun h => hu (by rw [h, Finset.card_compl_add_card, Fintype.card_fin])) _
      have h5 : pairing a (Pi.single tᶜ (1 : D)) = 0 :=
        congr(($((congrFun ha t.card).trans (Function.update_of_ne ht _ _))).hom ⟨_, h4⟩)
      rw [pairing_single] at h5
      simpa [smul_smul, complSign_mul_self] using congrArg (complSign tᶜ • ·) h5
    obtain ⟨r, c, hc⟩ := h a (fun t _ => h3 t) fun t _ => congrFun h2 t
    have h4 : toFamily v hv a p =
        ∑ l, toFamily v hv (z l) p ≫ ν (r l) + toFamily v hv (δ c) p := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      rw [ModuleCat.hom_add, ModuleCat.hom_sum, LinearMap.add_apply, LinearMap.sum_apply]
      refine (toFamily_apply v hv a x).trans (.trans ?_ (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun l _ => congrArg (ν (r l)).hom (toFamily_apply v hv (z l) x))
          (toFamily_apply v hv (δ c) x)).symm)
      simp only [pairing_apply, map_sum, map_zsmul, map_smul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hc tᶜ (Finset.subset_univ _), smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    obtain ⟨g, hg⟩ : ∃ g, e.hom ≫ toFamily v hv (δ c) p = X.d (-p) (-p + 1) ≫ g := by
      have h5 := d_toFamily v hv c p
      obtain rfl | ⟨q, rfl⟩ : p = 0 ∨ ∃ q, p = q + 1 := by
        cases p <;> simp
      · refine ⟨0, ?_⟩
        rw [← h5, HomologicalComplex.shape _ _ _ (by simp), Limits.zero_comp, Limits.comp_zero,
          Limits.comp_zero]
      · have hq : embeddingDownNat.f q = -(q + 1 : ℕ) + 1 := by simp
        refine ⟨((freeComplex v hv).extendXIso _ hq).hom ≫ toFamily v hv c q, ?_⟩
        rw [HomologicalComplex.extend_d_eq _ _ (hi _) hq, Category.assoc, Category.assoc,
          Iso.inv_hom_id_assoc, ← h5]
        rfl
    refine ⟨r, g, ?_⟩
    rw [← h1, show F a = _ from congrArg (e.hom ≫ ·) h4, Preadditive.comp_add, Preadditive.comp_sum,
      hg]
    exact congrArg (· + _) (Finset.sum_congr rfl fun l _ => (Category.assoc _ _ _).symm)

end Module

/-- Isomorphic modules have the same Koszul cohomology. -/
private theorem isExactAt_iff_of_iso {M N : ModuleCat.{u} D} (e : M ≅ N) (l : ℕ) :
    IsExactAt (fun j => Module.toModuleEnd ℤ M (v j)) Finset.univ l ↔
      IsExactAt (fun j => Module.toModuleEnd ℤ N (v j)) Finset.univ l :=
  isExactAt_iff_of_bijective (g := e.toLinearEquiv.toLinearMap.toAddMonoidHom.toIntLinearMap)
    e.toLinearEquiv.bijective
    (fun _ _ => LinearMap.ext fun x => (e.toLinearEquiv.map_smul _ x).symm) l

/-- The Koszul cohomology of zero. -/
private theorem isExactAt_of_isZero {M : ModuleCat.{u} D} (h : Limits.IsZero M) (l : ℕ) :
    IsExactAt (fun j => Module.toModuleEnd ℤ M (v j)) Finset.univ l := by
  have := ModuleCat.subsingleton_of_isZero h
  exact fun a _ _ => ⟨0, fun t _ => Subsingleton.elim _ _⟩

section Complex

variable [HasDerivedCategory.{w} (ModuleCat.{u} D)]

/-- No arrows from the Koszul complex in a degree where the cohomology vanishes. -/
private theorem eq_zero_of_isZero {p : ℕ} {L : DerivedCategory (ModuleCat.{u} D)}
    (hL : ∀ (i : ℤ) (l : ℕ), l ≠ p → IsExactAt (fun j =>
      Module.toModuleEnd ℤ ((homologyFunctor (ModuleCat.{u} D) i).obj L) (v j)) Finset.univ l)
    {i q : ℤ} (hq : i + p + q = 0)
    (h : Limits.IsZero ((homologyFunctor (ModuleCat.{u} D) i).obj L))
    (φ : (freeObject v hv)⟦q⟧ ⟶ L) : φ = 0 := by
  obtain ⟨σ, -⟩ := HaveSameArrows.shift (𝟭 _) (freeObject v hv) hq
  have h1 (ψ : freeObject v hv ⟶ L⟦i + (p : ℤ)⟧) : ψ = 0 := by
    let K := Q.objPreimage L
    let e : Q.obj K ≅ L := Q.objObjPreimageIso L
    let e' (l : ℤ) : (homologyFunctor _ l).obj L ≅ K.homology l :=
      (homologyFunctor _ l).mapIso e.symm ≪≫ (homologyFunctorFactors _ l).app K
    obtain ⟨θ, hθ, hθ', -⟩ := exists_totalArrow v hv (i + p)
    obtain ⟨a, ha⟩ := hθ K (ψ ≫ e.inv⟦i + (p : ℤ)⟧' )
    obtain ⟨c, hc⟩ := (isTotallyExactAt_iff_isExactAt_homology K hv (i + p) fun l _ r hr =>
      (isExactAt_iff_of_iso v (e' l) r).1 (hL l r hr)).2
        (isExactAt_of_isZero v (h.of_iso (by rw [add_sub_cancel_right]; exact (e' i).symm)) p) a.1
          fun t _ => congrFun a.2 t
    rw [← cancel_mono (e.inv⟦i + (p : ℤ)⟧' ), ← ha, Limits.zero_comp]
    exact (hθ' K a).2 ⟨c, funext fun t => hc t t.subset_univ⟩
  exact (σ L).symm.injective ((h1 _).trans (h1 _).symm)

/-- The cohomology of the two parts of a truncation. -/
private theorem isIso_homology_of_distTriang {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {T : Triangle (DerivedCategory C)}
    (hT : T ∈ distTriang (DerivedCategory C)) {n : ℤ} (h₁ : T.obj₁.IsLE n)
    (h₃ : T.obj₃.IsGE (n + 1)) (l : ℤ) :
    (l ≤ n → IsIso ((homologyFunctor C l).map T.mor₁)) ∧
      (n < l → IsIso ((homologyFunctor C l).map T.mor₂)) := by
  constructor <;> intro hl
  · have := (HomologySequence.mono_homologyMap_mor₁_iff T hT (l - 1) l).2
      ((isZero_of_isGE T.obj₃ (n + 1) (l - 1) (by omega)).eq_of_src _ _)
    have := (HomologySequence.epi_homologyMap_mor₁_iff T hT l).2
      ((isZero_of_isGE T.obj₃ (n + 1) l (by omega)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  · have := (HomologySequence.mono_homologyMap_mor₂_iff T hT l).2
      ((isZero_of_isLE T.obj₁ n l hl).eq_of_src _ _)
    have := (HomologySequence.epi_homologyMap_mor₂_iff T hT l (l + 1) rfl).2
      ((isZero_of_isLE T.obj₁ n (l + 1) (by omega)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _

/-- The arrows from the Koszul complex to a module are generated by those of finitely many cocycles
if the Koszul cohomology of the module is. -/
theorem hasFiniteArrows_singleFunctor {M : ModuleCat.{u} D} {K : Type*} {ν : K → (M ⟶ M)}
    {p : ℕ} (h : IsFiniteAt (fun a => (ν a).hom) (fun j => Module.toModuleEnd ℤ M (v j))
      Finset.univ p) {i q : ℤ} (hq : i + p + q = 0) :
    HasFiniteArrows ((freeObject v hv)⟦q⟧) fun a => (singleFunctor _ i).map (ν a) := by
  let F := singleFunctor (ModuleCat.{u} D) 0 ⋙ shiftFunctor _ (p : ℤ)
  refine HasFiniteArrows.of_haveSameArrows (F := F) (X := freeObject v hv)
    ((HaveSameArrows.of_fullyFaithful F _ (shiftFunctor _ q)).trans (.of_iso ?_ (.refl _)))
      (hasFiniteArrows_shift v hv h)
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (shiftFunctorAdd _ (p : ℤ) q).symm ≪≫
    (singleFunctors _).shiftIso _ i 0 (by omega)

/-- **The arrows of one degree from the Koszul complex** to a complex whose cohomology has Koszul
cohomology in one degree only are finitely generated if this is, for one cohomology module. -/
theorem hasFiniteArrows_freeObject {L : DerivedCategory (ModuleCat.{u} D)} {K : Type*}
    (ν : K → (L ⟶ L)) {p : ℕ} (hp : ∀ (i : ℤ) (l : ℕ), l ≠ p → IsExactAt (fun j =>
      Module.toModuleEnd ℤ ((homologyFunctor (ModuleCat.{u} D) i).obj L) (v j)) Finset.univ l)
    {i q : ℤ} (hq : i + p + q = 0)
    (h : IsFiniteAt (fun a => ((homologyFunctor (ModuleCat.{u} D) i).map (ν a)).hom) (fun j =>
      Module.toModuleEnd ℤ ((homologyFunctor (ModuleCat.{u} D) i).obj L) (v j)) Finset.univ p) :
    HasFiniteArrows ((freeObject v hv)⟦q⟧) ν := by
  let H (l : ℤ) := homologyFunctor (ModuleCat.{u} D) l
  let S (M : ModuleCat.{u} D) := ∀ l ≠ p, IsExactAt (fun j => Module.toModuleEnd ℤ M (v j)) .univ l
  have hS {M M' : ModuleCat.{u} D} (e : M ≅ M') (h : S M) : S M' := fun l hl =>
    (isExactAt_iff_of_iso v e l).1 (h l hl)
  have hS0 {M : ModuleCat.{u} D} (h : Limits.IsZero M) : S M := fun l _ => isExactAt_of_isZero v h l
  have key {T : Triangle (DerivedCategory (ModuleCat.{u} D))}
      (hT : T ∈ distTriang _) {n : ℤ} (h₁ : T.obj₁.IsLE n) (h₃ : T.obj₃.IsGE (n + 1))
      (h : ∀ l, S ((H l).obj T.obj₂)) (l : ℤ) : S ((H l).obj T.obj₁) ∧ S ((H l).obj T.obj₃) := by
    obtain ⟨h1, h2⟩ := isIso_homology_of_distTriang hT h₁ h₃ l
    obtain hl | hl := le_or_gt l n
    · have := h1 hl
      exact ⟨hS (asIso ((H l).map T.mor₁)).symm (h l), hS0 (isZero_of_isGE _ (n + 1) l (by omega))⟩
    · have := h2 hl
      exact ⟨hS0 (isZero_of_isLE _ n l hl), hS (asIso ((H l).map T.mor₂)) (h l)⟩
  let t : TStructure (DerivedCategory (ModuleCat.{u} D)) := TStructure.t
  let X := (freeObject v hv)⟦q⟧
  -- without the cohomology below
  let A := (t.truncLE (i - 1)).obj L
  let L₁ := (t.truncGT (i - 1)).obj L
  let f : L ⟶ L₁ := (t.truncGTπ (i - 1)).app L
  have hT := t.triangleLEGT_distinguished (i - 1) L
  have hA : A.IsLE (i - 1) := inferInstanceAs (t.IsLE ((t.truncLE (i - 1)).obj L) (i - 1))
  have hL₁ : L₁.IsGE (i - 1 + 1) := inferInstanceAs (t.IsGE ((t.truncGT (i - 1)).obj L) _)
  have hL (l : ℤ) : S ((H l).obj A) ∧ S ((H l).obj L₁) := key hT hA hL₁ hp l
  have hf : Function.Bijective fun φ : X ⟶ L => φ ≫ f := by
    constructor
    · intro φ φ' h
      obtain ⟨χ, hχ⟩ := Triangle.coyoneda_exact₂ _ hT (φ - φ')
        ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 h))
      rw [← sub_eq_zero, hχ, eq_zero_of_isZero v hv (fun l => (hL l).1) hq
        (isZero_of_isLE A (i - 1) i (by omega)) χ]
      exact Limits.zero_comp
    · intro φ
      let e (l : ℤ) : (H l).obj (A⟦(1 : ℤ)⟧) ≅ (H (1 + l)).obj A :=
        ((homologyFunctor _ 0).shiftIso 1 l (1 + l) rfl).app A
      obtain ⟨ψ, hψ⟩ := Triangle.coyoneda_exact₃ _ hT φ (eq_zero_of_isZero v hv
        (fun l => hS (e l).symm (hL (1 + l)).1) hq
          ((isZero_of_isLE A (i - 1) (1 + i) (by omega)).of_iso (e i)) _)
      exact ⟨ψ, hψ.symm⟩
  have hf' : IsIso ((H i).map f) := (isIso_homology_of_distTriang hT hA hL₁ i).2 (by omega)
  -- and without the cohomology above
  let M := (t.truncLE i).obj L₁
  let g : M ⟶ L₁ := (t.truncLEι i).app L₁
  let B := (t.truncGT i).obj L₁
  have hT' := t.triangleLEGT_distinguished i L₁
  have hM : M.IsLE i := inferInstanceAs (t.IsLE ((t.truncLE i).obj L₁) i)
  have hM' : M.IsGE i := by
    have : t.IsGE L₁ i := inferInstance
    exact inferInstanceAs (t.IsGE ((t.truncLE i).obj L₁) i)
  have hB : B.IsGE (i + 1) := inferInstanceAs (t.IsGE ((t.truncGT i).obj L₁) _)
  have hg (φ : X ⟶ L₁) : ∃ ψ, φ = ψ ≫ g := Triangle.coyoneda_exact₂ _ hT' φ
    (eq_zero_of_isZero v hv (fun l => (key hT' hM hB (fun l => (hL l).2) l).2) hq
      (isZero_of_isGE B (i + 1) i (by omega)) _)
  have hg' : IsIso ((H i).map g) := (isIso_homology_of_distTriang hT' hM hB i).1 le_rfl
  obtain ⟨N, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE M i
  let μ (a : K) : L₁ ⟶ L₁ := (t.truncGT (i - 1)).map (ν a)
  have hμ (a : K) : ν a ≫ f = f ≫ μ a := (t.truncGTπ (i - 1)).naturality (ν a)
  let ρ (a : K) : M ⟶ M := (t.truncLE i).map (μ a)
  have hρ (a : K) : ρ a ≫ g = g ≫ μ a := (t.truncLEι i).naturality (μ a)
  choose y hy using fun a => (singleFunctor _ i).map_surjective (e.inv ≫ ρ a ≫ e.hom)
  let E : (H i).obj L ≅ N := asIso ((H i).map f) ≪≫ (asIso ((H i).map g)).symm ≪≫
    (H i).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso _ i).app N
  have hE (a : K) : (H i).map (ν a) ≫ E.hom = E.hom ≫ y a := by
    have h1 : (H i).map (ν a) ≫ (H i).map f = (H i).map f ≫ (H i).map (μ a) := by
      rw [← Functor.map_comp, hμ, Functor.map_comp]
    have h2 : (H i).map (μ a) ≫ inv ((H i).map g) = inv ((H i).map g) ≫ (H i).map (ρ a) := by
      rw [IsIso.comp_inv_eq, Category.assoc, ← Functor.map_comp, hρ, Functor.map_comp,
        IsIso.inv_hom_id_assoc]
    have h3 : (H i).map (ρ a) ≫ (H i).map e.hom =
        (H i).map e.hom ≫ (H i).map ((singleFunctor _ i).map (y a)) := by
      rw [hy, ← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id_assoc]
    have h4 := (singleFunctorCompHomologyFunctorIso _ i).hom.naturality (y a)
    simp only [E, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom,
      Iso.app_hom, Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3]
    exact congrArg (_ ≫ _ ≫ _ ≫ ·) h4
  have h' : IsFiniteAt (fun a => (y a).hom) (fun j => Module.toModuleEnd ℤ N (v j)) .univ p :=
    h.of_bijective (g := E.toLinearEquiv.toLinearMap.toAddMonoidHom.toIntLinearMap)
      E.toLinearEquiv.bijective
      (fun _ _ => LinearMap.ext fun x => (E.toLinearEquiv.map_smul _ x).symm)
      fun a x => congr($(hE a) x)
  obtain ⟨m, z, hz⟩ := hasFiniteArrows_singleFunctor v hv h' hq
  choose w hw using fun l => hf.2 (z l ≫ e.inv ≫ g)
  refine ⟨m, w, fun φ => ?_⟩
  obtain ⟨ψ, hψ⟩ := hg (φ ≫ f)
  obtain ⟨r, hr⟩ := hz (ψ ≫ e.hom)
  refine ⟨r, hf.1 ?_⟩
  have h1 (l : Fin m) :
      (w l ≫ ν (r l)) ≫ f = (z l ≫ (singleFunctor _ i).map (y (r l))) ≫ e.inv ≫ g := by
    rw [Category.assoc, hμ, ← Category.assoc, show w l ≫ f = _ from hw l, hy]
    simp [hρ]
  change φ ≫ f = (∑ l, w l ≫ ν (r l)) ≫ f
  rw [Preadditive.sum_comp, Finset.sum_congr rfl fun l _ => h1 l, ← Preadditive.sum_comp, ← hr, hψ]
  simp

end Complex

end Koszul

end
