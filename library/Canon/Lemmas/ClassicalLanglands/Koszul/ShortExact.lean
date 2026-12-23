import Canon.Lemmas.ClassicalLanglands.Koszul.Coordinates
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Koszul complexes and short exact sequences

The cone and the iterated cone are exact in equivariant short exact sequences. So a triangulated
property holds for the Koszul complex of `n + 1` commuting endomorphisms once it holds for those of
the first `n` on the kernel and on the cokernel of the last one.

## Main results

* `CochainComplex.shortExact_iteratedConeMap`
* `CochainComplex.prop_koszulComplex_succ`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The cone is exact in short exact sequences of maps. -/
theorem shortExact_mappingConeMap {S T : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact)
    (hT : T.ShortExact) (φ : S ⟶ T) :
    (ShortComplex.mk (mappingCone.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂)
      (mappingCone.map φ.τ₂ φ.τ₃ S.g T.g φ.comm₂₃) (by
        rw [← mappingCone.map_comp]
        ext i
        simp [mappingCone.map, mappingCone.ext_from_iff _ (i + 1) i rfl])).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_
  have hSi := hS.map_of_exact (HomologicalComplex.eval C (ComplexShape.up ℤ) (i + 1))
  have hTi := hT.map_of_exact (HomologicalComplex.eval C (ComplexShape.up ℤ) i)
  have : Mono (S.f.f (i + 1)) := hSi.mono_f
  have : Mono (T.f.f i) := hTi.mono_f
  have : Epi (S.g.f (i + 1)) := hSi.epi_g
  have : Epi (T.g.f i) := hTi.epi_g
  let f := (mappingCone.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂).f i
  let g := (mappingCone.map φ.τ₂ φ.τ₃ S.g T.g φ.comm₂₃).f i
  have f₁ : f ≫ (mappingCone.fst φ.τ₂).1.v i (i + 1) rfl =
      (mappingCone.fst φ.τ₁).1.v i (i + 1) rfl ≫ S.f.f (i + 1) := by
    simp [f, mappingCone.map, mappingCone.ext_from_iff _ (i + 1) i rfl]
  have f₂ : f ≫ (mappingCone.snd φ.τ₂).v i i (add_zero i) =
      (mappingCone.snd φ.τ₁).v i i (add_zero i) ≫ T.f.f i := by
    simp [f, mappingCone.map, mappingCone.ext_from_iff _ (i + 1) i rfl]
  have g₁ : g ≫ (mappingCone.fst φ.τ₃).1.v i (i + 1) rfl =
      (mappingCone.fst φ.τ₂).1.v i (i + 1) rfl ≫ S.g.f (i + 1) := by
    simp [g, mappingCone.map, mappingCone.ext_from_iff _ (i + 1) i rfl]
  have g₂ : g ≫ (mappingCone.snd φ.τ₃).v i i (add_zero i) =
      (mappingCone.snd φ.τ₂).v i i (add_zero i) ≫ T.g.f i := by
    simp [g, mappingCone.map, mappingCone.ext_from_iff _ (i + 1) i rfl]
  have g₃ : (mappingCone.inl φ.τ₂).v (i + 1) i (by omega) ≫ g =
      S.g.f (i + 1) ≫ (mappingCone.inl φ.τ₃).v (i + 1) i (by omega) := by
    simp [g, mappingCone.map]
  have g₄ : (mappingCone.inr φ.τ₂).f i ≫ g = T.g.f i ≫ (mappingCone.inr φ.τ₃).f i := by
    simp [g, mappingCone.map]
  have hmono : Mono f := Preadditive.mono_of_cancel_zero _ fun {Z} a ha => by
    refine (mappingCone.ext_to_iff _ i (i + 1) rfl _ _).2 ⟨?_, ?_⟩
    · rw [zero_comp]
      refine zero_of_comp_mono (S.f.f (i + 1)) ?_
      rw [Category.assoc, ← f₁, reassoc_of% ha, zero_comp]
    · rw [zero_comp]
      refine zero_of_comp_mono (T.f.f i) ?_
      rw [Category.assoc, ← f₂, reassoc_of% ha, zero_comp]
  have hepi : Epi g := Preadditive.epi_of_cancel_zero _ fun {Z} a ha => by
    refine (mappingCone.ext_from_iff _ (i + 1) i rfl _ _).2 ⟨?_, ?_⟩
    · rw [comp_zero]
      refine zero_of_epi_comp (S.g.f (i + 1)) ?_
      rw [← reassoc_of% g₃, ha, comp_zero]
    · rw [comp_zero]
      refine zero_of_epi_comp (T.g.f i) ?_
      rw [← reassoc_of% g₄, ha, comp_zero]
  refine ShortComplex.ShortExact.mk' ?_ hmono hepi
  have hlift : ∀ {Z : C} (a : Z ⟶ _), a ≫ g = 0 → {l : Z ⟶ _ // l ≫ f = a} := fun {Z} a ha => by
    have h₁ : (a ≫ (mappingCone.fst φ.τ₂).1.v i (i + 1) rfl) ≫ S.g.f (i + 1) = 0 := by
      rw [Category.assoc, ← g₁, reassoc_of% ha, zero_comp]
    have h₂ : (a ≫ (mappingCone.snd φ.τ₂).v i i (add_zero i)) ≫ T.g.f i = 0 := by
      rw [Category.assoc, ← g₂, reassoc_of% ha, zero_comp]
    obtain ⟨l₁, hl₁⟩ : {l : Z ⟶ S.X₁.X (i + 1) //
        l ≫ S.f.f (i + 1) = a ≫ (mappingCone.fst φ.τ₂).1.v i (i + 1) rfl} :=
      KernelFork.IsLimit.lift' hSi.fIsKernel _ h₁
    obtain ⟨l₂, hl₂⟩ : {l : Z ⟶ T.X₁.X i //
        l ≫ T.f.f i = a ≫ (mappingCone.snd φ.τ₂).v i i (add_zero i)} :=
      KernelFork.IsLimit.lift' hTi.fIsKernel _ h₂
    refine ⟨l₁ ≫ (mappingCone.inl φ.τ₁).v (i + 1) i (by omega) + l₂ ≫ (mappingCone.inr φ.τ₁).f i,
      (mappingCone.ext_to_iff _ i (i + 1) rfl _ _).2 ⟨?_, ?_⟩⟩
    · rw [Category.assoc, f₁, Preadditive.add_comp, Category.assoc, Category.assoc,
        mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc, zero_comp, comp_zero,
        add_zero]
      exact hl₁
    · rw [Category.assoc, f₂, Preadditive.add_comp, Category.assoc, Category.assoc,
        mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_comp, comp_zero,
        zero_add]
      exact hl₂
  exact ShortComplex.exact_of_f_is_kernel _ (@KernelFork.IsLimit.ofι' _ _ _ _ _ _ _ f _ hlift hmono)

omit [Abelian C] in
/-- Equivariant maps of cones commute with the induced endomorphisms. -/
theorem coneEndo_comp_map [Preadditive C] [HasBinaryBiproducts C] {L L' : CochainComplex C ℤ}
    {f g : L ⟶ L} {f' g' : L' ⟶ L'} {a : L ⟶ L'} (hf : f ≫ a = a ≫ f') (hg : g ≫ a = a ≫ g')
    (h : f ≫ g = g ≫ f) (h' : f' ≫ g' = g' ≫ f') :
    coneEndo f g h ≫ mappingCone.map f f' a a hf = mappingCone.map f f' a a hf ≫ coneEndo f' g' h' := by
  simp only [coneEndo, ← mappingCone.map_comp, hg]

/-- Iterated cones are exact in equivariant short exact sequences. -/
theorem shortExact_iteratedConeMap : ∀ (n : ℕ) {S : ShortComplex (CochainComplex C ℤ)},
    S.ShortExact → ∀ (φ : Fin n → (S ⟶ S)) (h : ∀ i j, φ i ≫ φ j = φ j ≫ φ i),
    ∀ w, (ShortComplex.mk
      (iteratedConeMap n (fun i => (φ i).τ₁) (fun i => (φ i).τ₂)
        (fun i j => congrArg ShortComplex.Hom.τ₁ (h i j))
        (fun i j => congrArg ShortComplex.Hom.τ₂ (h i j)) S.f fun i => (φ i).comm₁₂)
      (iteratedConeMap n (fun i => (φ i).τ₂) (fun i => (φ i).τ₃)
        (fun i j => congrArg ShortComplex.Hom.τ₂ (h i j))
        (fun i j => congrArg ShortComplex.Hom.τ₃ (h i j)) S.g fun i => (φ i).comm₂₃) w).ShortExact
  | 0, _, hS, _, _, _ => hS
  | n + 1, _, hS, φ, h, w => by
    refine shortExact_iteratedConeMap n (shortExact_mappingConeMap hS hS (φ 0))
      (fun i =>
        { τ₁ := coneEndo (φ 0).τ₁ (φ i.succ).τ₁ (congrArg ShortComplex.Hom.τ₁ (h _ _))
          τ₂ := coneEndo (φ 0).τ₂ (φ i.succ).τ₂ (congrArg ShortComplex.Hom.τ₂ (h _ _))
          τ₃ := coneEndo (φ 0).τ₃ (φ i.succ).τ₃ (congrArg ShortComplex.Hom.τ₃ (h _ _))
          comm₁₂ := coneEndo_comp_map (φ 0).comm₁₂ (φ i.succ).comm₁₂ _ _
          comm₂₃ := coneEndo_comp_map (φ 0).comm₂₃ (φ i.succ).comm₂₃ _ _ })
      (fun i j => ShortComplex.hom_ext _ _
        (coneEndo_comm _ _ _ (congrArg ShortComplex.Hom.τ₁ (h _ _))
          (congrArg ShortComplex.Hom.τ₁ (h _ _)) (congrArg ShortComplex.Hom.τ₁ (h _ _)))
        (coneEndo_comm _ _ _ (congrArg ShortComplex.Hom.τ₂ (h _ _))
          (congrArg ShortComplex.Hom.τ₂ (h _ _)) (congrArg ShortComplex.Hom.τ₂ (h _ _)))
        (coneEndo_comm _ _ _ (congrArg ShortComplex.Hom.τ₃ (h _ _))
          (congrArg ShortComplex.Hom.τ₃ (h _ _)) (congrArg ShortComplex.Hom.τ₃ (h _ _)))) w

variable {n : ℕ} {K M I Q : C}

/-- Koszul complexes are exact in equivariant short exact sequences. -/
theorem shortExact_koszulMap {fK : Fin n → (K ⟶ K)} {fM : Fin n → (M ⟶ M)} {fI : Fin n → (I ⟶ I)}
    (hK : ∀ i j, fK i ≫ fK j = fK j ≫ fK i) (hM : ∀ i j, fM i ≫ fM j = fM j ≫ fM i)
    (hI : ∀ i j, fI i ≫ fI j = fI j ≫ fI i) {a : K ⟶ M} {b : M ⟶ I} {w : a ≫ b = 0}
    (ha : ∀ i, fK i ≫ a = a ≫ fM i) (hb : ∀ i, fM i ≫ b = b ≫ fI i)
    (hS : (ShortComplex.mk a b w).ShortExact) :
    ∃ w', (ShortComplex.mk (koszulMap hK hM a ha) (koszulMap hM hI b hb) w').ShortExact := by
  let E := HomologicalComplex.single C (ComplexShape.up ℤ) 0
  let φ (i : Fin n) : (ShortComplex.mk a b w).map E ⟶ (ShortComplex.mk a b w).map E :=
    { τ₁ := E.map (fK i), τ₂ := E.map (fM i), τ₃ := E.map (fI i)
      comm₁₂ := by
        change E.map _ ≫ E.map _ = E.map _ ≫ E.map _
        rw [← E.map_comp, ← E.map_comp, ha i]
      comm₂₃ := by
        change E.map _ ≫ E.map _ = E.map _ ≫ E.map _
        rw [← E.map_comp, ← E.map_comp, hb i] }
  have hφ : ∀ i j, φ i ≫ φ j = φ j ≫ φ i := fun i j => by
    ext : 1
    exacts [(E.map_comp _ _).symm.trans ((congrArg E.map (hK i j)).trans (E.map_comp _ _)),
      (E.map_comp _ _).symm.trans ((congrArg E.map (hM i j)).trans (E.map_comp _ _)),
      (E.map_comp _ _).symm.trans ((congrArg E.map (hI i j)).trans (E.map_comp _ _))]
  have hw : koszulMap hK hM a ha ≫ koszulMap hM hI b hb = 0 := by
    ext m : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
    refine ((Category.comp_id _).symm.trans ?_).trans (zero_comp (f := 𝟙 _))
    rw [← sum_koszulProj_incl n fI hI m, Preadditive.comp_sum, zero_comp]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Category.assoc, reassoc_of% koszulMap_proj n fM fI hM hI b hb m s,
      reassoc_of% koszulMap_proj n fK fM hK hM a ha m s, reassoc_of% w, zero_comp, comp_zero]
  exact ⟨hw, shortExact_iteratedConeMap n (hS.map_of_exact E) φ hφ hw⟩

variable [HasDerivedCategory.{w} C] (P : ObjectProperty (DerivedCategory C)) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms]

/-- A triangulated property of Koszul complexes is checked on the kernel and on the cokernel of
the last endomorphism. -/
theorem prop_koszulComplex_succ {f : Fin (n + 1) → (M ⟶ M)} (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    {fK : Fin n → (K ⟶ K)} (hK : ∀ i j, fK i ≫ fK j = fK j ≫ fK i)
    {fI : Fin n → (I ⟶ I)} (hI : ∀ i j, fI i ≫ fI j = fI j ≫ fI i)
    {fQ : Fin n → (Q ⟶ Q)} (hQ : ∀ i j, fQ i ≫ fQ j = fQ j ≫ fQ i)
    {a : K ⟶ M} {b : M ⟶ I} {w : a ≫ b = 0} (h₁ : (ShortComplex.mk a b w).ShortExact)
    {c : I ⟶ M} {d : M ⟶ Q} {w' : c ≫ d = 0} (h₂ : (ShortComplex.mk c d w').ShortExact)
    (hbc : b ≫ c = f (Fin.last n))
    (ha : ∀ i, fK i ≫ a = a ≫ f i.castSucc) (hb : ∀ i, f i.castSucc ≫ b = b ≫ fI i)
    (hc : ∀ i, fI i ≫ c = c ≫ f i.castSucc) (hd : ∀ i, f i.castSucc ≫ d = d ≫ fQ i)
    (hPK : P (DerivedCategory.Q.obj (koszulComplex n fK hK)))
    (hPQ : P (DerivedCategory.Q.obj (koszulComplex n fQ hQ))) :
    P (DerivedCategory.Q.obj (koszulComplex (n + 1) f h)) := by
  let hM : ∀ i j : Fin n, f i.castSucc ≫ f j.castSucc = f j.castSucc ≫ f i.castSucc :=
    fun i j => h _ _
  obtain ⟨w₁, hS₁⟩ := shortExact_koszulMap hK hM hI ha hb h₁
  obtain ⟨w₂, hS₂⟩ := shortExact_koszulMap hI hM hQ hc hd h₂
  refine P.prop_of_iso (DerivedCategory.Q.mapIso (koszulSnocIso f h)).symm ?_
  have hlast : koszulMap hM hI b hb ≫ koszulMap hI hM c hc = lastKoszulMap f h := by
    simp only [lastKoszulMap, koszulMap, ← iteratedConeMap_comp, ← Functor.map_comp, hbc]
  have t₁₂ := rot_of_distTriang _ (DerivedCategory.triangleOfSES_distinguished hS₁)
  have t₂₃ := DerivedCategory.triangleOfSES_distinguished hS₂
  obtain ⟨o⟩ : Nonempty (Triangulated.Octahedron
      (show DerivedCategory.Q.map (koszulMap hM hI b hb) ≫
        DerivedCategory.Q.map (koszulMap hI hM c hc) = DerivedCategory.Q.map (lastKoszulMap f h) by
          rw [← Functor.map_comp, hlast]) t₁₂ t₂₃
      (DerivedCategory.mappingCone_triangle_distinguished (lastKoszulMap f h))) :=
    ⟨Triangulated.someOctahedron _ _ _ _⟩
  exact P.ext_of_isTriangulatedClosed₂ _ o.mem (P.le_shift 1 _ hPK) hPQ

end CochainComplex

end
