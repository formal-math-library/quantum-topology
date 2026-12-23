import Canon.Lemmas.CategoryTheory.Triangulated.CompactValues

/-!
# Resolutions from an exact functor with two adjoints

Let an exact functor `q` detect the degrees of objects and have a left adjoint `p` and a right
adjoint `r`.  Then the maps `p (q M) ⟶ M` and `M ⟶ r (q M)` begin resolutions.  For the direct image
along a closed immersion into a smooth stack they resolve coherent sheaves by perfect ones.

## Main results

* `CategoryTheory.Triangulated.hasResolutions_of_adjunction`
* `CategoryTheory.Triangulated.hasCoresolutions_of_adjunction`
-/

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated
open scoped ZeroObject

section Triangles

/-- Retracts of objects in high degrees are in high degrees. -/
instance isStableUnderRetracts_ge {Y : Type*} [Category* Y] [Preadditive Y] [HasZeroObject Y]
    [HasShift Y ℤ] [∀ n : ℤ, (shiftFunctor Y n).Additive] [Pretriangulated Y] (s : TStructure Y)
    (n : ℤ) : (s.ge n).IsStableUnderRetracts where
  of_retract i h := ((s.isGE_iff_orthogonal (n - 1) n (by ring) _).2 fun Z f hZ => by
    rw [← comp_id f, ← i.retract, ← assoc,
      s.zero_of_isLE_of_isGE (f ≫ i.i) (n - 1) n (by lia) hZ ⟨h⟩, zero_comp]).ge

variable {Y : Type*} [Category* Y] [Preadditive Y] [HasZeroObject Y] [HasShift Y ℤ]
  [∀ n : ℤ, (shiftFunctor Y n).Additive] [Pretriangulated Y] {s : TStructure Y} {T : Triangle Y}
  (hT : T ∈ distTriang Y) {n : ℤ}

include hT

/-- The cone of a map with a section is in lower degrees than its source. -/
theorem le_obj₃_of_section (h : s.le n T.obj₁) {σ : T.obj₂ ⟶ T.obj₁} (hσ : σ ≫ T.mor₁ = 𝟙 _) :
    s.le (n - 1) T.obj₃ := by
  refine ((s.isLE_iff_orthogonal (n - 1) n (by ring) _).2 fun Z f hZ => ?_).le
  have h1 : T.mor₂ = 0 := by
    rw [← id_comp T.mor₂, ← hσ, assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
  obtain ⟨f', rfl⟩ := Triangle.yoneda_exact₃ _ hT f (by rw [h1, zero_comp])
  rw [s.zero_of_isLE_of_isGE f' (n - 1) n (by lia) ⟨s.le_shift n 1 (n - 1) (by ring) _ h⟩ hZ,
    comp_zero]

/-- The cone of a map with a retraction is a retract of its target. -/
theorem exists_retract_obj₃ {ρ : T.obj₂ ⟶ T.obj₁} (hρ : T.mor₁ ≫ ρ = 𝟙 _) :
    Nonempty (Retract T.obj₃ T.obj₂) := by
  have h1 : T.mor₃ = 0 := by
    rw [← comp_id T.mor₃, ← Functor.map_id, ← hρ, Functor.map_comp, ← assoc,
      comp_distTriang_mor_zero₃₁ _ hT, zero_comp]
  obtain ⟨σ, hσ⟩ := Triangle.coyoneda_exact₃ _ hT (𝟙 T.obj₃) (by rw [h1, comp_zero])
  exact ⟨⟨σ, T.mor₂, hσ.symm⟩⟩

end Triangles

variable {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] {V : ObjectProperty B}

section Cells

instance isClosedUnderIsomorphisms_cells (m : ℤ) : (cells V m).IsClosedUnderIsomorphisms :=
  ⟨fun i h Φ _ _ _ hΦ => Φ.prop_of_iso i (h Φ hΦ)⟩

/-- The objects built from shifts are closed under extensions. -/
instance isTriangulatedClosed₂_cells (m : ℤ) : (cells V m).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ Φ _ _ _ hΦ => Φ.ext_of_isTriangulatedClosed₂ T hT (h₁ Φ hΦ) (h₃ Φ hΦ)

/-- Shifts of objects built from shifts. -/
theorem cells_shift {m a n : ℤ} (h : m + a ≤ n) {X : B} (hX : cells V m X) : cells V n (X⟦a⟧) := by
  intro Φ _ _ _ hΦ
  let Ψ := Φ.inverseImage (shiftFunctor B a)
  have : Ψ.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ =>
    Φ.ext_of_isTriangulatedClosed₂ _ (Triangle.shift_distinguished T hT a) h₁ h₃
  exact hX Ψ fun P hP i hi => Φ.prop_of_iso ((shiftFunctorAdd B i a).app P) (hΦ P hP _ (by lia))

end Cells

variable {Y : Type*} [Category* Y] [Preadditive Y] [HasZeroObject Y] [HasShift Y ℤ]
  [∀ n : ℤ, (shiftFunctor Y n).Additive] [Pretriangulated Y]
  {t : TStructure B} {s : TStructure Y} {K : ObjectProperty Y} {p r : Y ⥤ B} {q : B ⥤ Y}
  [q.CommShift ℤ] [q.IsTriangulated]

/-- **Resolutions from a left adjoint.** -/
theorem hasResolutions_of_adjunction [K.IsTriangulated] [K.IsClosedUnderIsomorphisms]
    (adj : p ⊣ q) (hq : ∀ M n, s.le n (q.obj M) ↔ t.le n M) (hK : ∀ M, K M → K (q.obj (p.obj M)))
    (hs : ∀ M n, s.le n M → s.le n (q.obj (p.obj M)))
    (hV : ∀ M n, K M → s.le n M → V ((p.obj M)⟦n⟧)) : HasResolutions t V (K.inverseImage q) := by
  intro M n hM hn
  let i := shiftShiftNeg (p.obj (q.obj M)) n
  obtain ⟨M', g, h, hT⟩ := distinguished_cocone_triangle (i.hom ≫ adj.counit.app M)
  have hT' := q.map_distinguished _ hT
  refine ⟨_, M', _, g, h, hV _ _ hM ((hq _ _).2 hn), K.ext_of_isTriangulatedClosed₃ _ hT'
    (K.prop_of_iso (q.mapIso i.symm) (hK _ hM)) hM, (hq _ _).1 (le_obj₃_of_section hT'
      ((s.le n).prop_of_iso (q.mapIso i.symm) (hs _ _ ((hq _ _).2 hn)))
        (σ := adj.unit.app (q.obj M) ≫ q.map i.inv) ?_), hT⟩
  refine (assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (adj.right_triangle_components M))
  exact (q.map_comp _ _).symm.trans (congrArg q.map (i.inv_hom_id_assoc _))

/-- **Resolutions from a right adjoint.** -/
theorem hasCoresolutions_of_adjunction [IsTriangulated B] [K.IsStableUnderRetracts] (adj : q ⊣ r)
    (hq : ∀ M n, s.ge n (q.obj M) ↔ t.ge n M) (hK : ∀ M, K M → K (q.obj (r.obj M)))
    (hs : ∀ M n, s.ge n M → s.ge n (q.obj (r.obj M))) {b : ℤ} (hV : ∀ M, K M → V ((r.obj M)⟦-b⟧))
    {M : B} (hM : K (q.obj M)) {n : ℤ} (hn : t.ge n M) : HasCoresolutions t V b M := by
  suffices h : ∀ l : ℕ, ∀ M, K (q.obj M) → t.ge n M → ∃ (F Q : B) (f : F ⟶ M) (g : M ⟶ Q)
      (h : Q ⟶ F⟦(1 : ℤ)⟧), t.ge (n + l) F ∧ cells V b Q ∧ Triangle.mk f g h ∈ distTriang B by
    intro m
    obtain ⟨F, Q, f, g, h, hF, hQ, hT⟩ := h (m - n).toNat M hM hn
    exact ⟨F, Q, f, g, h, t.ge_antitone (by lia) _ hF, hQ, hT⟩
  intro l
  induction l with
  | zero => exact fun M hM hn => ⟨M, 0, 𝟙 M, 0, 0, by simpa using hn, fun Φ _ _ _ _ => Φ.prop_zero,
      contractible_distinguished M⟩
  | succ l ih =>
    intro M hM hn
    obtain ⟨M', g, h, hT⟩ := distinguished_cocone_triangle (adj.unit.app M)
    have hT' := q.map_distinguished _ hT
    obtain ⟨i⟩ := exists_retract_obj₃ hT' (adj.left_triangle_components M)
    obtain ⟨F, Q, f', g', h', hF, hQ, hT₁⟩ := ih M' (K.prop_of_retract i (hK _ hM))
      ((hq _ _).1 ((s.ge n).prop_of_retract i (hs _ _ ((hq _ _).2 hn))))
    have h1 := inv_rot_of_distTriang _ hT
    have h2 := Triangle.shift_distinguished _ hT₁ (-1)
    obtain ⟨Q', g'', h'', hT₂⟩ := distinguished_cocone_triangle
      (((Triangle.shiftFunctor B (-1)).obj (Triangle.mk f' g' h')).mor₁ ≫
        (Triangle.mk (adj.unit.app M) g h).invRotate.mor₁)
    exact ⟨_, Q', _, g'', h'', t.ge_shift (n + l) (-1) _ (by push_cast; ring) _ hF,
      (cells V b).ext_of_isTriangulatedClosed₂ _ (someOctahedron rfl h2 h1 hT₂).mem
        (cells_shift (by lia) hQ) fun Φ _ _ _ hΦ => Φ.prop_of_iso
          ((shiftFunctorCompIsoId B (-b) b (by ring)).app _) (hΦ _ (hV _ hM) _ le_rfl), hT₂⟩

end CategoryTheory.Triangulated
