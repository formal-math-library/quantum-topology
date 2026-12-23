import Canon.Lemmas.CategoryTheory.Triangulated.CompactElements
import Canon.Lemmas.CategoryTheory.Triangulated.FrameParts

/-!
# Compact objects that cover on finitely many charts

Let exact functors `r w`, `w ∈ l`, from a compactly generated triangulated category preserve
coproducts.  If they send an object `X` to compact objects, then a compact object maps to `X` so
that all these functors send the map to a split epimorphism.  Hence `X` is compact up to long
composites of maps which the functors send to zero.  If a functor `Q` sends such composites to zero
on the part of the category given by `l`, then `Q X` is a summand of a compact object there; this
holds for the truncations `X` of compact objects.

## Main results

* `CategoryTheory.Triangulated.exists_compact_isSplitEpi`: a compact object that covers.
* `CategoryTheory.Triangulated.exists_compact_ghosts`: compact up to composites.
* `CategoryTheory.Triangulated.exists_compact_toPart`: truncations of compact objects on a part.
-/

universe w v u

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick Opposite
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

/-- Maps from a compact object to the image of a coproduct are supported on finitely many
summands. -/
private theorem exists_finset_eq_sum {B : Type*} [Category* B] [Preadditive B] (q : C ⥤ B)
    [q.Additive] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) q] {E : B}
    (hE : factorsFiniteSums.{w} B E) {J : Type w} (V : J → C) (x : E ⟶ q.obj (∐ V)) :
    ∃ t : Finset J, x = ∑ i ∈ t, x ≫ q.map (CompactLocalizing.proj V i ≫ Sigma.ι V i) := by
  have h1 : IsColimit (Cofan.mk (q.obj (∐ V)) fun j => q.map (Sigma.ι V j)) :=
    isColimitCofanMkObjOfIsColimit q _ _ (coproductIsCoproduct V)
  have : HasCoproduct fun j => q.obj (V j) := ⟨⟨⟨_, h1⟩⟩⟩
  let e : (∐ fun j => q.obj (V j)) ≅ q.obj (∐ V) :=
    (coproductIsCoproduct fun j => q.obj (V j)).coconePointUniqueUpToIso h1
  have he (j) : Sigma.ι (fun j => q.obj (V j)) j ≫ e.hom = q.map (Sigma.ι V j) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ h1 ⟨j⟩
  have he' (j) : sigmaProj (fun j => q.obj (V j)) j =
      e.hom ≫ q.map (CompactLocalizing.proj V j) := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [← assoc, he, ← q.map_comp]
    obtain rfl | h := eq_or_ne i j
    · rw [ι_sigmaProj_self, CompactLocalizing.ι_proj_self, q.map_id]
    · rw [ι_sigmaProj_of_ne _ h, CompactLocalizing.ι_proj_of_ne _ h, q.map_zero]
  obtain ⟨t, ht⟩ := hE _ (x ≫ e.inv)
  refine ⟨t, ?_⟩
  rw [← cancel_mono e.inv, ← ht, sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he', q.map_comp, ← he]
  simp

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] {W : Type*} {D : W → Type*} [∀ w, Category* (D w)]
  [∀ w, Preadditive (D w)] [∀ w, HasZeroObject (D w)] [∀ w, HasShift (D w) ℤ]
  [∀ w (n : ℤ), (shiftFunctor (D w) n).Additive] [∀ w, Pretriangulated (D w)] {r : ∀ w, C ⥤ D w}
  [∀ w, (r w).CommShift ℤ] [∀ w, (r w).IsTriangulated] {s : TStructure C}
  {τ : ∀ w, TStructure (D w)} [LocallySmall.{w} C] {ι : Type w} (G : ι → C)
  (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) {l : Finset W}
  (hr : ∀ w ∈ l, ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (r w))

include G hG hdetect hr

/-- **A compact object that covers on finitely many charts.** -/
theorem exists_compact_isSplitEpi {X : C}
    (hX : ∀ w ∈ l, factorsFiniteSums.{w} (D w) ((r w).obj X)) :
    ∃ (K : C) (f : K ⟶ X), factorsFiniteSums.{w} C K ∧ ∀ w ∈ l, IsSplitEpi ((r w).map f) := by
  classical
  have key (m : Finset W) (hm : m ⊆ l) : ∃ (K : C) (f : K ⟶ X), factorsFiniteSums.{w} C K ∧
      ∀ w ∈ m, IsSplitEpi ((r w).map f) := by
    induction m using Finset.induction_on with
    | empty =>
      obtain ⟨o, -, ho⟩ := (factorsFiniteSums.{w} C).exists_prop_of_containsZero
      exact ⟨o, 0, ho, by simp⟩
    | insert w m hw ih =>
      obtain ⟨K, f, hK, hf⟩ := ih ((Finset.subset_insert w m).trans hm)
      have hwl : w ∈ l := hm (Finset.mem_insert_self w m)
      have := hr w hwl
      obtain ⟨a, ha, g, z, hz⟩ : ∃ a, factorsFiniteSums.{w} C a ∧ ∃ (g : a ⟶ X)
          (z : (r w).obj X ⟶ (r w).obj a), z ≫ (r w).map g = 𝟙 _ :=
        exists_compact_element (h := r w ⋙ preadditiveCoyoneda.obj (op ((r w).obj X)))
          (fun _ => exists_finset_eq_sum (r w) (hX w hwl)) G hG hdetect X (𝟙 ((r w).obj X))
      refine ⟨K ⊞ a, biprod.desc f g, ObjectProperty.ext_of_isTriangulatedClosed₂ _ _
        (binaryBiproductTriangle_distinguished K a) hK ha, fun w' hw' => ?_⟩
      obtain rfl | hw' := Finset.mem_insert.1 hw'
      · refine ⟨⟨⟨z ≫ (r w').map biprod.inr, ?_⟩⟩⟩
        rw [assoc, ← Functor.map_comp, biprod.inr_desc, hz]
      · obtain ⟨⟨s⟩⟩ := hf w' hw'
        refine ⟨⟨⟨s.section_ ≫ (r w').map biprod.inl, ?_⟩⟩⟩
        rw [assoc, ← Functor.map_comp, biprod.inl_desc, s.id]
  exact key l subset_rfl

/-- **Objects are compact up to composites of maps which finitely many charts send to zero.** -/
theorem exists_compact_ghosts (hrK : ∀ w ∈ l, ∀ K, factorsFiniteSums.{w} C K →
      factorsFiniteSums.{w} (D w) ((r w).obj K)) {X : C}
    (hX : ∀ w ∈ l, factorsFiniteSums.{w} (D w) ((r w).obj X)) (n : ℕ) :
    ∃ (K Y : C) (f : K ⟶ X) (g : X ⟶ Y) (h : Y ⟶ K⟦(1 : ℤ)⟧), factorsFiniteSums.{w} C K ∧
      ghosts r l n g ∧ Triangle.mk f g h ∈ distTriang C := by
  induction n with
  | zero =>
    exact ⟨0, X, 0, 𝟙 X, 0, (factorsFiniteSums.{w} C).prop_zero, trivial,
      contractible_distinguished₁ X⟩
  | succ n ih =>
    obtain ⟨K, Y, f, g, h, hK, hg, hT⟩ := ih
    have h1 := rot_of_distTriang _ hT
    obtain ⟨K', f', hK', hf'⟩ := exists_compact_isSplitEpi G hG hdetect hr (X := Y) fun w hw =>
      (factorsFiniteSums.{w} (D w)).ext_of_isTriangulatedClosed₂ _ ((r w).map_distinguished _ h1)
        (hX w hw) (hrK w hw _ ((factorsFiniteSums.{w} C).le_shift 1 _ hK))
    obtain ⟨Y', g', h', hT'⟩ := distinguished_cocone_triangle f'
    obtain ⟨K'', f'', h'', hT''⟩ := distinguished_cocone_triangle₁ (g ≫ g')
    refine ⟨K'', Y', f'', g ≫ g', h'', ?_, ⟨Y, g, g', hg, fun w hw => ?_, rfl⟩, hT''⟩
    · have h2 := (someOctahedron rfl h1 (rot_of_distTriang _ hT') (rot_of_distTriang _ hT'')).mem
      exact ((factorsFiniteSums.{w} C).prop_shift_iff_of_isStableUnderShift K'' (1 : ℤ)).1
        ((factorsFiniteSums.{w} C).ext_of_isTriangulatedClosed₂ _ h2
          ((factorsFiniteSums.{w} C).le_shift 1 _ hK) ((factorsFiniteSums.{w} C).le_shift 1 _ hK'))
    · have := hf' w hw
      have h2 : f' ≫ g' = 0 := comp_distTriang_mor_zero₁₂ _ hT'
      rw [← cancel_epi ((r w).map f'), comp_zero, ← Functor.map_comp, h2, Functor.map_zero]

/-- **Truncations of compact objects are covered on a part.** -/
theorem exists_compact_toPart (hrK : ∀ w ∈ l, ∀ K, factorsFiniteSums.{w} C K →
      factorsFiniteSums.{w} (D w) ((r w).obj K))
    (hle : ∀ w n X, s.le n X → (τ w).le n ((r w).obj X))
    (hge : ∀ w n X, s.ge n X → (τ w).ge n ((r w).obj X))
    (hcoh : ∀ w ∈ l, ∀ E, factorsFiniteSums.{w} (D w) E → ∀ (n : ℤ) (X Z : D w) (f : X ⟶ E)
      (g : E ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), (τ w).le n X → (τ w).ge (n + 1) Z →
        Triangle.mk f g h ∈ distTriang (D w) → factorsFiniteSums.{w} (D w) X)
    {Q : C ⥤ C} [Q.CommShift ℤ] [Q.IsTriangulated]
    (hQ : ∀ K, factorsFiniteSums.{w} C K → factorsFiniteSums.{w} C (Q.obj K)) {m : ℕ}
    (hm : ∀ (X Y : C) (f : X ⟶ Y), ghosts r l m f → (toPart r l).map (Q.map f) = 0)
    {F : C} (hF : factorsFiniteSums.{w} C F) {n : ℤ} {X Z : C} {f : X ⟶ F} {g : F ⟶ Z}
    {h : Z ⟶ X⟦(1 : ℤ)⟧} (hX : s.le n X) (hZ : s.ge (n + 1) Z)
    (hT : Triangle.mk f g h ∈ distTriang C) :
    ∃ (K : C) (κ : K ⟶ Q.obj X) (σ : (toPart r l).obj (Q.obj X) ⟶ (toPart r l).obj K),
      factorsFiniteSums.{w} C K ∧ σ ≫ (toPart r l).map κ = 𝟙 _ := by
  obtain ⟨K, Y, a, b, c, hK, hb, hT'⟩ := exists_compact_ghosts G hG hdetect hr hrK
    (fun w hw => hcoh w hw _ (hrK w hw F hF) n _ _ _ _ _ (hle w n X hX) (hge w _ Z hZ)
      ((r w).map_distinguished _ hT)) m
  obtain ⟨σ, hσ⟩ := Triangle.coyoneda_exact₂ _ ((toPart r l).map_distinguished _
    (Q.map_distinguished _ hT')) (𝟙 _) ((id_comp _).trans (hm _ _ _ hb))
  exact ⟨Q.obj K, Q.map a, σ, hQ K hK, hσ.symm⟩

end CategoryTheory.Triangulated
