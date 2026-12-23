import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Gluing compact generators along a cover by two opens

The formal part of the theorem of Neeman and of Bondal and Van den Bergh that quasi-coherent
sheaves on a quasi-compact separated scheme `X = Y ∪ U` have compact generators.

The data are triangulated categories `T`, `A`, `B`, `S` (for `X`, `Y`, `U` and `Y ∩ U`) and
adjunctions `LY ⊣ RY`, `LU ⊣ RU` out of `T` and `LS ⊣ RS` from `B` to `S`, all right adjoints
fully faithful and preserving coproducts, such that

* an object killed by `LY` is pushed forward from `U`;
* `LS` and `LY ∘ RU` kill the same objects of `B`;
* `LU ∘ RY` takes values in the objects pushed forward from `S`.

## Main results

* `CategoryTheory.Triangulated.factorsFiniteSums_of_localisations`: compactness is local.
* `CategoryTheory.Triangulated.exists_compact_lift`: `E ⊞ E⟦1⟧` extends to a compact object for
  every compact `E` of `A`.
* `CategoryTheory.Triangulated.exists_compact_generators`: compact generators glue.
-/

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick
open scoped ZeroObject

section Fst

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `P ⟶ X ⊞ Y ⟶ W` be a distinguished triangle and `F` a triangulated functor which makes
the component `Y ⟶ W` invertible. Then `F` makes `P ⟶ X` invertible. -/
lemma isIso_map_comp_fst (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] {P X Y W : C}
    {u : P ⟶ X ⊞ Y} {m : X ⊞ Y ⟶ W} {δ : W ⟶ P⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u m δ ∈ distTriang C) [IsIso (F.map (biprod.inr ≫ m))] :
    IsIso (F.map (u ≫ biprod.fst)) := by
  let g := F.map (biprod.inr ≫ m)
  let z : F.obj X ⟶ F.obj (X ⊞ Y) :=
    F.map biprod.inl - (F.map (biprod.inl ≫ m) ≫ inv g) ≫ F.map biprod.inr
  have hg : F.map biprod.inr ≫ F.map m = g := (F.map_comp _ _).symm
  have hz₁ : z ≫ F.map m = 0 := by
    simp only [z, Preadditive.sub_comp, assoc, hg]
    simp [g]
  have hz₂ : z ≫ F.map biprod.fst = 𝟙 _ := by
    simp only [z, Preadditive.sub_comp, assoc, ← F.map_comp, biprod.inl_fst, biprod.inr_fst,
      F.map_id, F.map_zero, comp_zero, sub_zero]
  have hT' := F.map_distinguished _ hT
  obtain ⟨t, ht⟩ : ∃ t : F.obj X ⟶ F.obj P, z = t ≫ F.map u :=
    Triangle.coyoneda_exact₂ _ hT' z hz₁
  have hsec : t ≫ F.map (u ≫ biprod.fst) = 𝟙 _ := by
    rw [F.map_comp, ← assoc, ← ht, hz₂]
  have hepi : Epi (F.map m) :=
    epi_of_epi_fac (f := inv g ≫ F.map biprod.inr) (h := 𝟙 _) (by simp [hg])
  have hmono : Mono (F.map u) := by
    refine Triangle.mono₁ _ hT' ((cancel_epi (F.map m)).1 ?_)
    exact (comp_distTriang_mor_zero₂₃ _ hT').trans comp_zero.symm
  have : Mono (F.map (u ≫ biprod.fst)) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} k hk => ?_
    rw [← cancel_mono (F.map u), zero_comp]
    have hum : F.map u ≫ F.map m = 0 := comp_distTriang_mor_zero₁₂ _ hT'
    have htot : F.map u =
        F.map (u ≫ biprod.fst) ≫ F.map biprod.inl +
          F.map (u ≫ biprod.snd) ≫ F.map biprod.inr := by
      rw [← F.map_comp, ← F.map_comp, ← F.map_add, assoc, assoc, ← Preadditive.comp_add,
        biprod.total, comp_id]
    have hsnd : k ≫ F.map (u ≫ biprod.snd) = 0 := by
      have h := congrArg (k ≫ · ≫ F.map m) htot
      simp only [hum, comp_zero, Preadditive.add_comp, Preadditive.comp_add, assoc, hg,
        reassoc_of% hk, zero_comp, zero_add] at h
      rw [← cancel_mono g, zero_comp, assoc]
      exact h.symm
    rw [htot, Preadditive.comp_add, reassoc_of% hk, reassoc_of% hsnd, zero_comp, zero_comp,
      add_zero]
  exact ⟨t, (cancel_mono (F.map (u ≫ biprod.fst))).1 (by rw [assoc, hsec, comp_id, id_comp]), hsec⟩

/-- Let `P ⟶ X ⊞ Y ⟶ W` be a distinguished triangle and `F` a triangulated functor which makes
the component `X ⟶ W` invertible. Then `F` makes `P ⟶ Y` invertible. -/
lemma isIso_map_comp_snd (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] {P X Y W : C}
    {u : P ⟶ X ⊞ Y} {m : X ⊞ Y ⟶ W} {δ : W ⟶ P⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u m δ ∈ distTriang C) [IsIso (F.map (biprod.inl ≫ m))] :
    IsIso (F.map (u ≫ biprod.snd)) := by
  let e := biprod.braiding X Y
  have hT₂ : Triangle.mk (u ≫ e.hom) (e.inv ≫ m) δ ∈ distTriang C :=
    isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _)
        ((assoc u e.hom e.inv).trans ((congrArg (u ≫ ·) e.hom_inv_id).trans
          ((comp_id u).trans (id_comp u).symm)))
        (comp_id _) ((congrArg (δ ≫ ·) (Functor.map_id _ _)).trans
          ((comp_id δ).trans (id_comp δ).symm)))
  have : IsIso (F.map (biprod.inr ≫ e.inv ≫ m)) := by
    have h : biprod.inr ≫ e.inv ≫ m = biprod.inl ≫ m := by
      rw [← assoc]; congr 1; simp [e]; ext <;> simp
    rw [h]; infer_instance
  have := isIso_map_comp_fst F hT₂
  have h : (u ≫ e.hom) ≫ biprod.fst = u ≫ biprod.snd := by simp [e]
  rwa [h] at this

end Fst

section Gluing

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [HasCoproducts.{w} T]
  {A : Type u₂} [Category.{v₂} A] [Preadditive A] [HasShift A ℤ] [HasZeroObject A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] [HasCoproducts.{w} A]
  {B : Type u₃} [Category.{v₃} B] [Preadditive B] [HasShift B ℤ] [HasZeroObject B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] [HasCoproducts.{w} B]
  {LY : T ⥤ A} {RY : A ⥤ T} (adjY : LY ⊣ RY)
  [LY.CommShift ℤ] [LY.IsTriangulated] [RY.CommShift ℤ] [RY.IsTriangulated]
  [RY.Full] [RY.Faithful] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) RY]
  {LU : T ⥤ B} {RU : B ⥤ T} (adjU : LU ⊣ RU)
  [LU.CommShift ℤ] [LU.IsTriangulated] [RU.CommShift ℤ] [RU.IsTriangulated]
  [RU.Full] [RU.Faithful]
  (hY : ∀ M, IsZero (LY.obj M) → IsIso (adjU.unit.app M))

omit [HasCoproducts.{w} T] [HasCoproducts.{w} A]
  [RY.CommShift ℤ] [RY.IsTriangulated] [RY.Full] [RY.Faithful]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) RY] in
include adjY in
/-- A map killed by `LY` dies in every object pushed forward from `A`. -/
lemma comp_eq_zero_of_map_eq_zero {X W : T} {a : A} {g : X ⟶ W} (hg : LY.map g = 0)
    (p : W ⟶ RY.obj a) : g ≫ p = 0 := by
  apply (adjY.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, hg, zero_comp, Functor.map_zero]

variable [∀ J : Type w, PreservesColimitsOfShape (Discrete J) RU]

omit [∀ J : Type w, PreservesColimitsOfShape (Discrete J) RU]
  [HasCoproducts.{w} T] [HasCoproducts.{w} B] [RU.CommShift ℤ] [RU.IsTriangulated]
  [RU.Full] [RU.Faithful] [LU.CommShift ℤ] [LU.IsTriangulated] [RY.CommShift ℤ]
  [RY.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) RY]
  [HasCoproducts.{w} A] in
/-- The fibre of the unit `M ⟶ RY (LY M)` is killed by `LY`. -/
lemma exists_fibre_triangle (M : T) :
    ∃ (F : T) (ι : F ⟶ M) (δ : RY.obj (LY.obj M) ⟶ F⟦(1 : ℤ)⟧),
      Triangle.mk ι (adjY.unit.app M) δ ∈ distTriang T ∧ IsZero (LY.obj F) := by
  obtain ⟨F, ι, δ, hT⟩ := distinguished_cocone_triangle₁ (adjY.unit.app M)
  exact ⟨F, ι, δ, hT, (Triangle.isZero₁_iff_isIso₂ _ (LY.map_distinguished _ hT)).2
    (inferInstanceAs (IsIso (LY.map (adjY.unit.app M))))⟩

include adjY adjU hY in
omit [RU.CommShift ℤ] [RU.IsTriangulated] [RU.Full] [RU.Faithful]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) RU] in
/-- **Compactness is local**: an object with compact images in `A` and in `B` is compact. -/
theorem factorsFiniteSums_of_localisations {X : T}
    (h₁ : factorsFiniteSums.{w} A (LY.obj X)) (h₂ : factorsFiniteSums.{w} B (LU.obj X)) :
    factorsFiniteSums.{w} T X := fun J N _ f => by
  classical
  have : PreservesColimitsOfSize.{w, w} LY := adjY.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{w, w} LU := adjU.leftAdjoint_preservesColimits
  obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict LY N h₁ (LY.map f)
  have hg : LY.map (f - f ≫ sigmaRestrict N s) = 0 := by
    rw [Functor.map_sub, LY.map_comp, hs, sub_self]
  choose F ι δ hF hF₀ using fun j => exists_fibre_triangle adjY (N j)
  have : RY.essImage.IsTriangulated := inferInstance
  have : ∀ J : Type w, RY.essImage.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    ⟨fun W ⟨p⟩ => by
      choose a ha using fun j => p.prop_diag_obj j
      let e : Discrete.functor (fun j => a ⟨j⟩) ⋙ RY ≅ p.diag :=
        Discrete.natIso fun j => (ha j).some
      exact ⟨colimit (Discrete.functor fun j => a ⟨j⟩), ⟨(isColimitOfPreserves RY
        (colimit.isColimit _)).coconePointsIsoOfNatIso p.isColimit e⟩⟩⟩
  have hι : RY.essImage.trW (Limits.Sigma.map ι) :=
    CompactLocalizing.trW_sigmaMap _ ι fun j => ObjectProperty.trW.mk _ (hF j) (RY.obj_mem_essImage _)
  obtain ⟨K, p, q, hK, ⟨a, ⟨i⟩⟩⟩ := hι
  obtain ⟨h, hh⟩ : ∃ h : X ⟶ ∐ F, f - f ≫ sigmaRestrict N s = h ≫ Limits.Sigma.map ι :=
    Triangle.coyoneda_exact₂ _ hK _ ((cancel_mono i.inv).1 (by
      change ((f - f ≫ sigmaRestrict N s) ≫ p) ≫ i.inv = 0 ≫ i.inv
      rw [assoc, comp_eq_zero_of_map_eq_zero adjY hg, zero_comp]))
  have hF₁ : IsZero (LY.obj (∐ F)) :=
    (IsZero.iff_id_eq_zero _).2 ((isColimitOfPreserves LY (coproductIsCoproduct F)).hom_ext
      fun j => (hF₀ j.as).eq_of_src _ _)
  obtain ⟨t, ht⟩ := exists_finset_comp_map_sigmaRestrict LU F h₂ (LU.map h)
  have hht : h ≫ sigmaRestrict F t = h := by
    have := hY _ hF₁
    refine (cancel_mono (adjU.unit.app (∐ F))).1 ((adjU.unit_naturality _).symm.trans
      (Eq.trans ?_ (adjU.unit_naturality h)))
    rw [LU.map_comp, ht]
  have hgt : (f - f ≫ sigmaRestrict N s) ≫ sigmaRestrict N t = f - f ≫ sigmaRestrict N s := by
    have hnat : Limits.Sigma.map ι ≫ sigmaRestrict N t =
        sigmaRestrict F t ≫ Limits.Sigma.map ι := Sigma.hom_ext _ _ fun j => by
      rw [Sigma.ι_map_assoc, ← assoc (Sigma.ι F j)]
      by_cases hj : j ∈ t
      · rw [ι_sigmaRestrict_of_mem N hj, ι_sigmaRestrict_of_mem F hj, Sigma.ι_map]
      · rw [ι_sigmaRestrict_of_notMem N hj, ι_sigmaRestrict_of_notMem F hj, comp_zero, zero_comp]
    rw [hh, assoc, hnat, ← assoc, hht]
  refine ⟨s ∪ t, ?_⟩
  have hss : (f ≫ sigmaRestrict N s) ≫ sigmaRestrict N s = f ≫ sigmaRestrict N s := by
    rw [assoc]
    congr 1
    conv_lhs => rw [sigmaRestrict, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j hj => by
      rw [assoc, ← sigmaRestrict, ι_sigmaRestrict_of_mem N hj]
  have hsum : f = f ≫ sigmaRestrict N s + (f - f ≫ sigmaRestrict N s) := by abel
  rw [hsum, Preadditive.add_comp, comp_sigmaRestrict_mono N Finset.subset_union_left hss,
    comp_sigmaRestrict_mono N Finset.subset_union_right hgt]

variable {S : Type u₄} [Category.{v₄} S] [Preadditive S] [HasShift S ℤ] [HasZeroObject S]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S] [HasCoproducts.{w} S]
  {LS : B ⥤ S} {RS : S ⥤ B} (adjS : LS ⊣ RS) [LS.CommShift ℤ] [LS.IsTriangulated]
  [RS.Full] [RS.Faithful] [RS.Additive] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) RS]
  (hK : ∀ b, IsZero (LS.obj b) ↔ IsZero (LY.obj (RU.obj b)))

include adjY adjU hY adjS hK in
omit [HasCoproducts.{w} T] [RY.CommShift ℤ] [RY.IsTriangulated]
  [RU.CommShift ℤ] [RU.IsTriangulated] [RU.Full] [RU.Faithful]
  [LS.CommShift ℤ] [LS.IsTriangulated] [RS.Full] [RS.Faithful] [HasCoproducts.{w} B]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) RY] [HasZeroObject S]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S] [HasCoproducts.{w} S]
  [HasShift S ℤ] in
/-- The restriction to `S` of a compact object of `A` is compact. -/
theorem factorsFiniteSums_restrict {E : A} (hE : factorsFiniteSums.{w} A E) :
    factorsFiniteSums.{w} S (LS.obj (LU.obj (RY.obj E))) := fun J x _ f => by
  have : PreservesColimitsOfSize.{w, w} LY := adjY.leftAdjoint_preservesColimits
  let g := adjU.homEquiv _ _ (adjS.homEquiv _ _ f)
  let Θ := RS ⋙ RU ⋙ LY
  have : RU.Additive := adjU.right_adjoint_additive
  have : Θ.Additive := inferInstanceAs (RS ⋙ RU ⋙ LY).Additive
  obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict Θ x hE
    (inv (adjY.counit.app E) ≫ LY.map g)
  refine ⟨s, (adjS.homEquiv _ _).injective ((adjU.homEquiv _ _).injective ?_)⟩
  rw [adjS.homEquiv_naturality_right, adjU.homEquiv_naturality_right]
  change g ≫ RU.map (RS.map (sigmaRestrict x s)) = g
  -- the unit at an object pushed forward from `S` is a monomorphism
  obtain ⟨F, ι, δ, hF, hF₀⟩ := exists_fibre_triangle adjY (RU.obj (RS.obj (∐ x)))
  have hι : ι = 0 := by
    have := hY F hF₀
    have hk : IsZero (LS.obj (LU.obj F)) :=
      (hK _).2 (hF₀.of_iso (LY.mapIso (asIso (adjU.unit.app F)).symm))
    rw [← (adjU.homEquiv _ _).apply_symm_apply ι,
      ← (adjS.homEquiv _ _).apply_symm_apply ((adjU.homEquiv _ _).symm ι), hk.eq_of_src
      ((adjS.homEquiv _ _).symm _) 0]
    simp [Adjunction.homEquiv_unit]
  have hmono : Mono (adjY.unit.app (RU.obj (RS.obj (∐ x)))) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} k hk => ?_
    obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ hF k hk
    exact hl.trans ((congrArg (l ≫ ·) hι).trans comp_zero)
  have hs' : LY.map g ≫ LY.map (RU.map (RS.map (sigmaRestrict x s))) = LY.map g :=
    (cancel_epi (inv (adjY.counit.app E))).1 ((assoc _ _ _).symm.trans hs)
  refine (cancel_mono (adjY.unit.app (RU.obj (RS.obj (∐ x))))).1
    ((adjY.unit_naturality _).symm.trans (Eq.trans ?_ (adjY.unit_naturality g)))
  rw [LY.map_comp, hs']

variable (hBC : ∀ x : A, IsIso (adjS.unit.app (LU.obj (RY.obj x))))
  [IsTriangulated B] [LocallySmall.{w} B] [IsTriangulated S] [LocallySmall.{w} S]
  {κ : Type w} (Q : κ → B)
  (hQ : ∀ i, factorsFiniteSums.{w} B (Q i)) (hQker : ∀ i, IsZero (LS.obj (Q i)))
  (hQgen : ∀ k : B, IsZero (LS.obj k) →
    (∀ (i : κ) (n : ℤ) (f : (Q i)⟦n⟧ ⟶ k), f = 0) → IsZero k)
  {γ : Type w} (G : γ → B) (hG : ∀ i, factorsFiniteSums.{w} B (G i))
  (hGgen : ∀ b : B, (∀ (i : γ) (n : ℤ) (f : (G i)⟦n⟧ ⟶ b), f = 0) → IsZero b)

include adjY adjU hY adjS hK hBC hQ hQker hQgen hG hGgen in
/-- **Extension of compact objects**: for compact `E` in `A` the sum `E ⊞ E⟦1⟧` is the
restriction of a compact object of `T`. -/
theorem exists_compact_lift {E : A} (hE : factorsFiniteSums.{w} A E) :
    ∃ P : T, factorsFiniteSums.{w} T P ∧ Nonempty (LY.obj P ≅ E ⊞ E⟦(1 : ℤ)⟧) := by
  let E' := E ⊞ E⟦(1 : ℤ)⟧
  have hE' : factorsFiniteSums.{w} A E' :=
    (factorsFiniteSums.{w} A).ext_of_isTriangulatedClosed₂ _
      (binaryBiproductTriangle_distinguished E (E⟦(1 : ℤ)⟧)) hE
      ((factorsFiniteSums.{w} A).le_shift 1 E hE)
  obtain ⟨a, ha, ⟨j⟩⟩ := exists_lift_biprod_shift adjS Q hQ hQker hQgen G hG hGgen
    (factorsFiniteSums_restrict adjY adjU hY adjS hK hE)
  let Φ := RY ⋙ LU ⋙ LS
  have : PreservesBinaryBiproduct E (E⟦(1 : ℤ)⟧) Φ :=
    preservesBinaryBiproduct_of_preservesBiproduct Φ _ _
  let j' : LS.obj a ≅ Φ.obj E' :=
    j ≪≫ biprod.mapIso (Iso.refl _) ((Φ.commShiftIso (1 : ℤ)).app E).symm ≪≫
      (Φ.mapBiprod E (E⟦(1 : ℤ)⟧)).symm
  have := hBC E'
  let m₂ : a ⟶ LU.obj (RY.obj E') :=
    adjS.homEquiv _ _ j'.hom ≫ inv (adjS.unit.app (LU.obj (RY.obj E')))
  have hm₂ : LS.map m₂ = j'.hom := by
    apply (adjS.homEquiv _ _).injective
    rw [adjS.homEquiv_unit]
    refine (adjS.unit.naturality m₂).symm.trans ?_
    simp [m₂, Φ]
  -- hence `LY ∘ RU` inverts `m₂` as well
  have hm₂' : IsIso (LY.map (RU.map m₂)) := by
    obtain ⟨k, p, q, hk⟩ := distinguished_cocone_triangle m₂
    have h₀ : IsZero (LS.obj k) := (Triangle.isZero₃_iff_isIso₁ _ (LS.map_distinguished _ hk)).2
      (show IsIso (LS.map m₂) from hm₂ ▸ inferInstance)
    exact (Triangle.isZero₃_iff_isIso₁ _
      ((RU ⋙ LY).map_distinguished _ hk)).1 ((hK k).1 h₀)
  let m : RY.obj E' ⊞ RU.obj a ⟶ RU.obj (LU.obj (RY.obj E')) :=
    biprod.desc (adjU.unit.app (RY.obj E')) (RU.map m₂)
  obtain ⟨P, u, δ, hP⟩ := distinguished_cocone_triangle₁ m
  have : IsIso (LY.map (biprod.inr ≫ m)) := by
    have h : biprod.inr ≫ m = RU.map m₂ := biprod.inr_desc _ _
    rw [h]; exact hm₂'
  have : IsIso (LU.map (biprod.inl ≫ m)) := by
    have h : biprod.inl ≫ m = adjU.unit.app (RY.obj E') := biprod.inl_desc _ _
    rw [h]; infer_instance
  have h₁ := isIso_map_comp_fst LY hP
  have h₂ := isIso_map_comp_snd LU hP
  let iY : LY.obj P ≅ E' :=
    asIso (LY.map (u ≫ biprod.fst)) ≪≫ asIso (adjY.counit.app E')
  let iU : LU.obj P ≅ a :=
    asIso (LU.map (u ≫ biprod.snd)) ≪≫ asIso (adjU.counit.app a)
  exact ⟨P, factorsFiniteSums_of_localisations adjY adjU hY
    ((factorsFiniteSums.{w} A).prop_of_iso iY.symm hE')
    ((factorsFiniteSums.{w} B).prop_of_iso iU.symm ha), ⟨iY⟩⟩

include adjY adjU hY adjS hK hBC hQ hQker hQgen hG hGgen in
/-- **Compact generators glue**: if `A` and `B` have compact generators, and so has the kernel of
restriction from `B` to `S`, then `T` has compact generators. -/
theorem exists_compact_generators {β : Type w} (E : β → A)
    (hE : ∀ i, factorsFiniteSums.{w} A (E i))
    (hEgen : ∀ x : A, (∀ (i : β) (n : ℤ) (f : (E i)⟦n⟧ ⟶ x), f = 0) → IsZero x) :
    ∃ P : κ ⊕ β → T, (∀ i, factorsFiniteSums.{w} T (P i)) ∧
      ∀ M : T, (∀ (i : κ ⊕ β) (n : ℤ) (f : (P i)⟦n⟧ ⟶ M), f = 0) → IsZero M := by
  choose L hL hL' using fun i =>
    exists_compact_lift adjY adjU hY adjS hK hBC Q hQ hQker hQgen G hG hGgen (hE i)
  have hQY : ∀ i, IsZero (LY.obj (RU.obj (Q i))) := fun i => (hK _).1 (hQker i)
  refine ⟨Sum.elim (fun i => RU.obj (Q i)) L, fun i => ?_, fun M hM => ?_⟩
  · rcases i with i | i
    · exact factorsFiniteSums_of_localisations adjY adjU hY
        ((factorsFiniteSums.{w} A).prop_of_isZero (hQY i))
        ((factorsFiniteSums.{w} B).prop_of_iso (asIso (adjU.counit.app (Q i))).symm (hQ i))
    · exact hL i
  obtain ⟨F, ι, δ, hF, hF₀⟩ := exists_fibre_triangle adjY M
  have := hY F hF₀
  have hk : IsZero (LS.obj (LU.obj F)) :=
    (hK _).2 (hF₀.of_iso (LY.mapIso (asIso (adjU.unit.app F)).symm))
  -- the part supported away from `Y` vanishes
  have hF₁ : IsZero (LU.obj F) := hQgen _ hk fun i n f => by
    let h : (RU.obj (Q i))⟦n⟧ ⟶ F :=
      (RU.commShiftIso n).inv.app (Q i) ≫ RU.map f ≫ inv (adjU.unit.app F)
    have h₀ : IsZero (LY.obj (((RU.obj (Q i))⟦n⟧)⟦(1 : ℤ)⟧)) :=
      (((shiftFunctor A (1 : ℤ)).map_isZero
        (((shiftFunctor A n).map_isZero (hQY i)).of_iso ((LY.commShiftIso n).app _)))).of_iso
        ((LY.commShiftIso (1 : ℤ)).app _)
    obtain ⟨l, hl⟩ : ∃ l, h⟦(1 : ℤ)⟧' = l ≫ δ :=
      Triangle.coyoneda_exact₁ _ hF (h⟦(1 : ℤ)⟧' ) (by
        change h⟦(1 : ℤ)⟧' ≫ ι⟦(1 : ℤ)⟧' = 0
        rw [← Functor.map_comp]
        exact (congrArg _ (hM (Sum.inl i) n (h ≫ ι))).trans (Functor.map_zero _ _ _))
    have hh : h = 0 := by
      apply (shiftFunctor T (1 : ℤ)).map_injective
      rw [Functor.map_zero, hl, ← (adjY.homEquiv _ _).apply_symm_apply l,
        h₀.eq_of_src ((adjY.homEquiv _ _).symm l) 0, adjY.homEquiv_unit, RY.map_zero,
        comp_zero, zero_comp]
    apply RU.map_injective
    rw [RU.map_zero, ← cancel_epi ((RU.commShiftIso n).inv.app (Q i)), comp_zero,
      ← cancel_mono (inv (adjU.unit.app F)), zero_comp, assoc]
    exact hh
  have hF₂ : IsZero F := (RU.map_isZero hF₁).of_iso (asIso (adjU.unit.app F))
  have hη : IsIso (adjY.unit.app M) := (Triangle.isZero₁_iff_isIso₂ _ hF).1 hF₂
  refine (RY.map_isZero (hEgen _ fun i n f => ?_)).of_iso (asIso (adjY.unit.app M))
  let r : (LY.obj ((L i)⟦n⟧)) ⟶ (E i)⟦n⟧ :=
    (LY.commShiftIso n).hom.app (L i) ≫ ((hL' i).some.hom ≫ biprod.fst)⟦n⟧'
  have : Epi r := by
    have : IsSplitEpi ((hL' i).some.hom ≫ biprod.fst) :=
      ⟨⟨⟨biprod.inl ≫ (hL' i).some.inv, by simp⟩⟩⟩
    infer_instance
  have hrf : r ≫ f = 0 := by
    apply (adjY.homEquiv _ _).injective
    have h := hM (Sum.inr i) n (adjY.homEquiv _ _ (r ≫ f) ≫ inv (adjY.unit.app M))
    have h' : adjY.homEquiv _ _ (r ≫ f) = 0 :=
      (cancel_mono (inv (adjY.unit.app M))).1 (h.trans zero_comp.symm)
    rw [h', adjY.homEquiv_unit, RY.map_zero, comp_zero]
  exact (cancel_epi r).1 (hrf.trans comp_zero.symm)

end Gluing

end CategoryTheory.Triangulated
