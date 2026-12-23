import Canon.DefectTQFT.Orbifold.Proofs.Family.Coherence
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothedTransport
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedGluing
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedTriangulation

/-!
# Smoothed coordinates on a disjoint union

Smoothed barycentric coordinates of two triangulated manifolds, extended by zero, are smoothed
barycentric coordinates of the disjoint union.  The same is so for triangulated bordisms with full
ends.

## Main definitions

* `DefectTQFT.SmoothedTriangulation.sum`: the disjoint union of two closed manifolds.
* `DefectTQFT.SmoothedBordism.sum`: the disjoint union of two bordisms.

## Main result

* `TriangulationB.IsSmoothed.sum`: smoothed coordinates on a disjoint union.
-/

open Function
open scoped Manifold ContDiff

universe u

noncomputable section

namespace DefectTQFT

/-- Functions on the vertices of two triangulations, extended by zero to the vertices of their
disjoint union. -/
abbrev sumCoord {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {T₁ : TriangulationB X}
    {T₂ : TriangulationB Y} (l₁ : X → Fin T₁.numVertices → ℝ) (l₂ : Y → Fin T₂.numVertices → ℝ) :
    X ⊕ Y → Fin (T₁.sum T₂).numVertices → ℝ :=
  Sum.elim (fun x => extend inlV (l₁ x) 0) fun y => extend inrV (l₂ y) 0

end DefectTQFT

namespace TriangulationB

open DefectTQFT

/-- **Smoothed coordinates on a disjoint union** are those of the parts, extended by zero. -/
theorem IsSmoothed.sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace H X] [ChartedSpace H Y] {T₁ : TriangulationB X}
    {T₂ : TriangulationB Y} {ε : ℝ} {l₁ : X → Fin T₁.numVertices → ℝ}
    {l₂ : Y → Fin T₂.numVertices → ℝ} (h₁ : T₁.IsSmoothed I ε l₁) (h₂ : T₂.IsSmoothed I ε l₂) :
    (T₁.sum T₂).IsSmoothed I ε (sumCoord l₁ l₂) where
  contMDiff := .sumElim (.function_extend strictMono_inlV.injective h₁.contMDiff)
    (.function_extend strictMono_inrV.injective h₂.contMDiff)
  isSmoothedAt p := by
    rcases p with x | y
    · have h := h₁.isSmoothedAt x
      exact h.of_part strictMono_inlV.injective (fun _ hs => image_inlV_mem.2 hs) sum_apply_inlV
        ((norm_nonneg _).trans_lt h.norm_sub_lt) fun _ => rfl
    · have h := h₂.isSmoothedAt y
      exact h.of_part strictMono_inrV.injective (fun _ hs => image_inrV_mem.2 hs) sum_apply_inrV
        ((norm_nonneg _).trans_lt h.norm_sub_lt) fun _ => rfl

end TriangulationB

namespace DefectTQFT

variable {m : ℕ} {X Y X' Y' P : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {W' : BordismB X' Y'}

/-- Near an end of a disjoint union of bordisms the smoothed coordinates are those of the end, when
this is so for the two bordisms. -/
private theorem sumCoord_map {A A' B B' : Type u} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] {T : TriangulationB A} {T' : TriangulationB A'}
    {S : TriangulationB B} {S' : TriangulationB B'} {f : Fin T.numVertices → Fin S.numVertices}
    {f' : Fin T'.numVertices → Fin S'.numVertices} (hf : Injective f) (hf' : Injective f')
    (hff' : Injective (sumMap f f')) {c : A → Fin T.numVertices → ℝ}
    {c' : A' → Fin T'.numVertices → ℝ} {l : B → Fin S.numVertices → ℝ}
    {l' : B' → Fin S'.numVertices → ℝ} {j : A → B} {j' : A' → B'}
    (hl : ∀ x, l (j x) = extend f (c x) 0) (hl' : ∀ x, l' (j' x) = extend f' (c' x) 0)
    (p : A ⊕ A') : sumCoord l l' (Sum.map j j' p) = extend (sumMap f f') (sumCoord c c' p) 0 := by
  rcases p with x | y
  · simp only [sumCoord, Sum.map_inl, Sum.elim_inl, hl]
    rw [hf.extend_extend_zero strictMono_inlV.injective,
      strictMono_inlV.injective.extend_extend_zero hff']
    exact congrArg (extend · _ _) (funext fun v =>
      (sumCasesV_inlV (fun a => inlV (f a)) (fun a => inrV (f' a)) v).symm)
  · simp only [sumCoord, Sum.map_inr, Sum.elim_inr, hl']
    rw [hf'.extend_extend_zero strictMono_inrV.injective,
      strictMono_inrV.injective.extend_extend_zero hff']
    exact congrArg (extend · _ _) (funext fun v =>
      (sumCasesV_inrV (fun a => inlV (f a)) (fun a => inrV (f' a)) v).symm)

/-- Smoothed coordinates on a disjoint union of triangulated bordisms. -/
theorem BordismTriangulation.IsSmoothed.sum {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y} {τ₁' : OrderedTriangulation X'} {τ₂' : OrderedTriangulation Y'}
    {t : BordismTriangulation W τ₁ τ₂} {t' : BordismTriangulation W' τ₁' τ₂'} {ε : ℝ}
    {l₁ : X.carrier → Fin τ₁.toTriangulation.numVertices → ℝ}
    {l₂ : Y.carrier → Fin τ₂.toTriangulation.numVertices → ℝ}
    {l₁' : X'.carrier → Fin τ₁'.toTriangulation.numVertices → ℝ}
    {l₂' : Y'.carrier → Fin τ₂'.toTriangulation.numVertices → ℝ}
    {l : W.carrier → Fin t.toTriangulation.numVertices → ℝ}
    {l' : W'.carrier → Fin t'.toTriangulation.numVertices → ℝ} (h : t.IsSmoothed ε l₁ l₂ l)
    (h' : t'.IsSmoothed ε l₁' l₂' l') (ht : t.IsFull) (ht' : t'.IsFull) :
    (FullEndsTriangulation.toBordismTriangulation (τ₁ := τ₁.sum τ₁') (τ₂ := τ₂.sum τ₂')
      (ht.toFullEnds.sum ht'.toFullEnds)).IsSmoothed ε (sumCoord l₁ l₁') (sumCoord l₂ l₂')
      (sumCoord l l') where
  toIsSmoothed := h.toIsSmoothed.sum h'.toIsSmoothed
  exists_inCollar := by
    obtain ⟨δ, hδ, hl⟩ := h.exists_inCollar
    obtain ⟨δ', hδ', hl'⟩ := h'.exists_inCollar
    refine ⟨min δ δ', lt_min hδ hδ', fun ⟨b, p⟩ hb => ?_⟩
    refine Eq.trans ?_ (sumCoord_map t.strictMono_inVertex.injective
      t'.strictMono_inVertex.injective
      (strictMono_sumMap t.strictMono_inVertex t'.strictMono_inVertex).injective
      (fun x => hl (b, x) (hb.trans_le (min_le_left _ _)))
      (fun x => hl' (b, x) (hb.trans_le (min_le_right _ _))) p)
    rcases p with x | x <;> rfl
  exists_outCollar := by
    obtain ⟨δ, hδ, hl⟩ := h.exists_outCollar
    obtain ⟨δ', hδ', hl'⟩ := h'.exists_outCollar
    refine ⟨min δ δ', lt_min hδ hδ', fun ⟨b, p⟩ hb => ?_⟩
    refine Eq.trans ?_ (sumCoord_map t.strictMono_outVertex.injective
      t'.strictMono_outVertex.injective
      (strictMono_sumMap t.strictMono_outVertex t'.strictMono_outVertex).injective
      (fun x => hl (b, x) (hb.trans_le (min_le_left _ _)))
      (fun x => hl' (b, x) (hb.trans_le (min_le_right _ _))) p)
    rcases p with x | x <;> rfl

/-- The disjoint union of two triangulations with smoothed coordinates. -/
def SmoothedTriangulation.sum (s : SmoothedTriangulation X) (t : SmoothedTriangulation Y) :
    SmoothedTriangulation (X.sum Y) where
  toOrderedTriangulation := s.toOrderedTriangulation.sum t.toOrderedTriangulation
  coord := sumCoord s.coord t.coord
  isSmoothed := s.isSmoothed.sum t.isSmoothed

variable {V : BordismB (X.sum X') P} {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y}
  {s' : SmoothedTriangulation X'} {t' : SmoothedTriangulation Y'} {r : SmoothedTriangulation P}

/-- The disjoint union of two triangulated bordisms with smoothed coordinates, carried along a
diffeomorphism, with renumbered vertices and another triangulation of the outgoing end. -/
def SmoothedBordism.sum {u : SmoothedBordism W s t} {u' : SmoothedBordism W' s' t'}
    (hu : u.toBordismTriangulation.IsFull) (hu' : u'.toBordismTriangulation.IsFull)
    (Φ : (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier)
    {φ : P.carrier → (Y.sum Y').carrier} (hin : ∀ p, Φ ((W.sum W').inCollar p) = V.inCollar p)
    (hout : ∀ p, Φ ((W.sum W').outCollar (p.1, φ p.2)) = V.outCollar p)
    (E : EndIso r.toTriangulation (t.sum t').toTriangulation φ)
    (hE : ∀ x v, r.coord x v = (t.sum t').coord (φ x) (E.e v)) {n : ℕ}
    (σ : Fin (u.toTriangulation.sum u'.toTriangulation).numVertices ≃ Fin n)
    (hσ₀ : StrictMono fun v => σ (sumMap u.inVertex u'.inVertex v))
    (hσ₁ : StrictMono fun v => σ (sumMap u.outVertex u'.outVertex (E.e v))) :
    SmoothedBordism V (s.sum s') r where
  toBordismTriangulation := FullEndsTriangulation.toBordismTriangulation
    ((hu.toFullEnds.sum hu'.toFullEnds).transport Φ
      (EndIso.refl (s.sum s').toTriangulation fun _ => rfl) E (fun x => hin (_, x))
      (fun x => hout (_, x)) σ hσ₀ hσ₁)
  coord q := sumCoord u.coord u'.coord (Φ.symm q) ∘ σ.symm
  isSmoothed := by
    have h := FullEndsTriangulation.isSmoothed_transport (u.isSmoothed.sum u'.isSmoothed hu hu') Φ
      (EndIso.refl (s.sum s').toTriangulation fun _ => rfl) E ⟨1, one_pos, fun p _ => hin p⟩
      ⟨1, one_pos, fun p _ => hout p⟩ (fun x => hin (_, x)) (fun x => hout (_, x)) σ hσ₀ hσ₁
    rwa [show r.coord = fun x => sumCoord t.coord t'.coord (φ x) ∘ E.e from
      funext fun x => funext (hE x)]

end DefectTQFT

end
