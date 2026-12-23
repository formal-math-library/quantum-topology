import Canon.Bordism.Monoidal
import Canon.DefectTQFT.Orbifold.Proofs.Family.SumVertices
import Canon.DefectTQFT.Orbifold.Proofs.Family.Transport

/-!
# Disjoint unions of triangulations with full ends

The disjoint union of triangulations with full ends is one. The correspondences of the vertices
of iterated disjoint unions carry it to triangulations of the cylinders of the associator, of
the unitors and, once the vertices are renumbered, of the symmetry.

## Main definitions

* `DefectTQFT.FullEndsTriangulation.sum`: the disjoint union.
* `DefectTQFT.sumAssocEndIso`, `DefectTQFT.sumSwapEndIso`, `DefectTQFT.emptySumEndIso`,
  `DefectTQFT.sumEmptyEndIso`: the correspondences of disjoint unions.
-/

open Set Function AbstractSimplicialComplex
open scoped Manifold ContDiff

universe u

noncomputable section

namespace DefectTQFT

variable {X Y Z V : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace V]

/-- A triangulation of an empty space has no vertex. -/
theorem isEmpty_fin_numVertices [IsEmpty X] (T : TriangulationB X) :
    IsEmpty (Fin T.numVertices) := by
  classical
  exact ⟨fun v => IsEmpty.false (T.toHomeomorph ⟨Pi.single v 1, mem_iUnion₂.2
    ⟨{v}, T.singleton_mem v, single_mem_stdSimplex ℝ v, fun i hi =>
      Pi.single_eq_of_ne (fun h => hi (Finset.mem_singleton.2 h)) 1⟩⟩)⟩

/-- A bijection out of a disjoint union which carries the simplices and the points of each part
correctly is a correspondence. -/
def EndIso.ofParts {T₁ : TriangulationB X} {T₂ : TriangulationB Y} {T : TriangulationB V}
    {φ : X ⊕ Y → V} (e : Fin (T₁.sum T₂).numVertices ≃ Fin T.numVertices)
    (hmem : ∀ s ∈ T.faces, (∃ t ∈ T₁.faces, (t.image inlV).image e = s) ∨
      ∃ t ∈ T₂.faces, (t.image inrV).image e = s)
    (h₁ : ∀ t ∈ T₁.faces, (t.image inlV).image e ∈ T.faces)
    (h₂ : ∀ t ∈ T₂.faces, (t.image inrV).image e ∈ T.faces)
    (a₁ : ∀ (a : T₁.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, y'.1 (e (inlV v)) = a.1 v) → T.toHomeomorph y' = φ (Sum.inl (T₁.toHomeomorph a)))
    (a₂ : ∀ (b : T₂.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, y'.1 (e (inrV v)) = b.1 v) → T.toHomeomorph y' = φ (Sum.inr (T₂.toHomeomorph b))) :
    EndIso (T₁.sum T₂) T φ where
  e := e
  mem_iff s := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hmem _ h with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
      · exact Finset.image_injective e.injective he ▸ image_inlV_mem.2 ht
      · exact Finset.image_injective e.injective he ▸ image_inrV_mem.2 ht
    · rcases mem_sum_faces.1 h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact h₁ t ht
      · exact h₂ t ht
  apply y y' h := by
    rcases exists_point_of_part y with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact (a₁ a y' fun v => (h _).trans (ha v)).trans (congrArg φ (sum_apply_inlV a y ha)).symm
    · exact (a₂ b y' fun v => (h _).trans (hb v)).trans (congrArg φ (sum_apply_inrV b y hb)).symm

/-- The two orders of the parts of a disjoint union correspond. -/
def sumSwapEndIso (T₁ : TriangulationB X) (T₂ : TriangulationB Y) :
    EndIso (T₁.sum T₂) (T₂.sum T₁) Sum.swap := by
  have hl : ∀ t : Finset (Fin T₁.numVertices),
      (t.image (inlV (T₂ := T₂))).image (sumSwapEquiv T₁ T₂) = t.image inrV := fun t => by
    simp [Finset.image_image, Function.comp_def]
  have hr : ∀ t : Finset (Fin T₂.numVertices),
      (t.image (inrV (T₁ := T₁))).image (sumSwapEquiv T₁ T₂) = t.image inlV := fun t => by
    simp [Finset.image_image, Function.comp_def]
  refine EndIso.ofParts (sumSwapEquiv _ _) (fun s hs => ?_)
    (fun t ht => (hl t).symm ▸ image_inrV_mem.2 ht) (fun t ht => (hr t).symm ▸ image_inlV_mem.2 ht)
    (fun a y' h => sum_apply_inrV a y' fun v => (congrArg y'.1 (sumSwapEquiv_inlV v)).symm.trans
      (h v))
    fun b y' h => sum_apply_inlV b y' fun v => (congrArg y'.1 (sumSwapEquiv_inrV v)).symm.trans
      (h v)
  rcases mem_sum_faces.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact Or.inr ⟨t, ht, hr t⟩
  · exact Or.inl ⟨t, ht, hl t⟩

/-- The regrouping of the vertices of a disjoint union of three triangulations. -/
def sumAssocEquiv (T₁ : TriangulationB X) (T₂ : TriangulationB Y) (T₃ : TriangulationB Z) :
    Fin ((T₁.sum T₂).sum T₃).numVertices ≃ Fin (T₁.sum (T₂.sum T₃)).numVertices :=
  finCongr (Nat.add_assoc T₁.numVertices T₂.numVertices T₃.numVertices)

/-- The regrouping on the first part. -/
@[simp]
theorem sumAssocEquiv_inlV_inlV {T₁ : TriangulationB X} {T₂ : TriangulationB Y}
    {T₃ : TriangulationB Z} (a : Fin T₁.numVertices) :
    sumAssocEquiv T₁ T₂ T₃ (inlV (inlV a)) = inlV a :=
  Fin.ext rfl

/-- The regrouping on the middle part. -/
@[simp]
theorem sumAssocEquiv_inlV_inrV {T₁ : TriangulationB X} {T₂ : TriangulationB Y}
    {T₃ : TriangulationB Z} (b : Fin T₂.numVertices) :
    sumAssocEquiv T₁ T₂ T₃ (inlV (inrV b)) = inrV (inlV b) :=
  Fin.ext rfl

/-- The regrouping on the last part. -/
@[simp]
theorem sumAssocEquiv_inrV {T₁ : TriangulationB X} {T₂ : TriangulationB Y}
    {T₃ : TriangulationB Z} (c : Fin T₃.numVertices) :
    sumAssocEquiv T₁ T₂ T₃ (inrV c) = inrV (inrV c) :=
  Fin.ext (Nat.add_assoc T₁.numVertices T₂.numVertices c)

/-- The two groupings of a disjoint union of three triangulations correspond. -/
def sumAssocEndIso (T₁ : TriangulationB X) (T₂ : TriangulationB Y) (T₃ : TriangulationB Z) :
    EndIso ((T₁.sum T₂).sum T₃) (T₁.sum (T₂.sum T₃)) (Equiv.sumAssoc X Y Z) := by
  have hl : ∀ t : Finset (Fin T₁.numVertices), ((t.image (inlV (T₂ := T₂))).image
      (inlV (T₂ := T₃))).image (sumAssocEquiv T₁ T₂ T₃) = t.image inlV := fun t => by
    simp [Finset.image_image, Function.comp_def]
  have hm : ∀ t : Finset (Fin T₂.numVertices), ((t.image (inrV (T₁ := T₁))).image
      (inlV (T₂ := T₃))).image (sumAssocEquiv T₁ T₂ T₃) = (t.image inlV).image inrV := fun t => by
    simp [Finset.image_image, Function.comp_def]
  have hr : ∀ t : Finset (Fin T₃.numVertices), (t.image (inrV (T₁ := T₁.sum T₂))).image
      (sumAssocEquiv T₁ T₂ T₃) = (t.image inrV).image inrV := fun t => by
    simp [Finset.image_image, Function.comp_def]
  refine EndIso.ofParts (sumAssocEquiv _ _ _) (fun s hs => ?_) (fun t ht => ?_)
    (fun t ht => (hr t).symm ▸ image_inrV_mem.2 (image_inrV_mem.2 ht))
    (fun a y' h => ?_) fun c y' h => ?_
  · rcases mem_sum_faces.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨_, image_inlV_mem.2 ht, hl t⟩
    · rcases mem_sum_faces.1 ht with ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
      · exact Or.inl ⟨_, image_inrV_mem.2 hr', hm r⟩
      · exact Or.inr ⟨r, hr', hr r⟩
  · rcases mem_sum_faces.1 ht with ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    · exact (hl r).symm ▸ image_inlV_mem.2 hr'
    · exact (hm r).symm ▸ image_inrV_mem.2 (image_inlV_mem.2 hr')
  · rcases exists_point_of_part a with ⟨a₁, ha⟩ | ⟨a₂, ha⟩
    · rw [sum_apply_inlV a₁ a ha]
      exact sum_apply_inlV a₁ y' fun v =>
        ((congrArg y'.1 (sumAssocEquiv_inlV_inlV v)).symm.trans (h _)).trans (ha v)
    · rw [sum_apply_inrV a₂ a ha]
      obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
        (strictMono_inlV (T₁ := T₂) (T₂ := T₃)).injective (fun s hs => image_inlV_mem.2 hs) a₂
      have hzv : ∀ v, z.1 (inlV v) = a₂.1 v := fun v =>
        (congrFun hz _).trans (strictMono_inlV.injective.extend_apply _ _ v)
      refine (sum_apply_inrV z y' (TriangulationB.apply_eq_of_comp_eq (A := T₂)
        strictMono_inrV.injective strictMono_inlV.injective a₂ z y' hzv fun v => ?_)).trans
        (congrArg Sum.inr (sum_apply_inlV a₂ z hzv))
      exact ((congrArg y'.1 (sumAssocEquiv_inlV_inrV v)).symm.trans (h _)).trans (ha v)
  · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (strictMono_inrV (T₁ := T₂) (T₂ := T₃)).injective (fun s hs => image_inrV_mem.2 hs) c
    have hzv : ∀ v, z.1 (inrV v) = c.1 v := fun v =>
      (congrFun hz _).trans (strictMono_inrV.injective.extend_apply _ _ v)
    exact (sum_apply_inrV z y' (TriangulationB.apply_eq_of_comp_eq (A := T₃)
      strictMono_inrV.injective strictMono_inrV.injective c z y' hzv fun v =>
        (congrArg y'.1 (sumAssocEquiv_inrV v)).symm.trans (h v))).trans
      (congrArg Sum.inr (sum_apply_inrV c z hzv))

/-- A triangulation corresponds to its disjoint union with one of an empty space before it. -/
def emptySumEndIso [IsEmpty X] (T₁ : TriangulationB X) (T₂ : TriangulationB Y) :
    EndIso T₂ (T₁.sum T₂) (Sum.inr : Y → X ⊕ Y) where
  e := Equiv.ofBijective inrV ⟨strictMono_inrV.injective, fun v =>
    (exists_inlV_or_inrV v).resolve_left fun h => (isEmpty_fin_numVertices T₁).false h.choose⟩
  mem_iff _ := image_inrV_mem
  apply b y' h := sum_apply_inrV b y' h

/-- A triangulation corresponds to its disjoint union with one of an empty space after it. -/
def sumEmptyEndIso [IsEmpty Y] (T₁ : TriangulationB X) (T₂ : TriangulationB Y) :
    EndIso T₁ (T₁.sum T₂) (Sum.inl : X → X ⊕ Y) where
  e := Equiv.ofBijective inlV ⟨strictMono_inlV.injective, fun v =>
    (exists_inlV_or_inrV v).resolve_right fun h => (isEmpty_fin_numVertices T₂).false h.choose⟩
  mem_iff _ := image_inlV_mem
  apply a y' h := sum_apply_inlV a y' h

namespace FullEndsTriangulation

variable {m : ℕ} {M N M' N' : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {W' : BordismB M' N'} {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier}
  {T₀' : TriangulationB M'.carrier} {T₁' : TriangulationB N'.carrier}

/-- The disjoint union of two triangulations with full ends. -/
def sum (A : FullEndsTriangulation W T₀ T₁) (B : FullEndsTriangulation W' T₀' T₁') :
    FullEndsTriangulation (W.sum W') (T₀.sum T₀') (T₁.sum T₁') where
  T := A.T.sum B.T
  isOfClass := by
    refine ⟨le_rfl, fun s hs => ?_⟩
    rcases (A.T.mem_sum_faces B.T).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact A.isOfClass.exists_extension_image (fun p => isLocalDiffeomorphAt_inl (n := ∞) p)
        (by simp) (Fin.castAdd_injective _ _) (A.T.sum_toHomeomorph_of_castAdd B.T) ht
    · exact B.isOfClass.exists_extension_image (fun p => isLocalDiffeomorphAt_inr (n := ∞) p)
        (by simp) (Fin.natAdd_injective _ _) (A.T.sum_toHomeomorph_of_natAdd B.T) ht
  ι₀ := sumMap A.ι₀ B.ι₀
  ι₁ := sumMap A.ι₁ B.ι₁
  strictMono₀ := strictMono_sumMap A.strictMono₀ B.strictMono₀
  strictMono₁ := strictMono_sumMap A.strictMono₁ B.strictMono₁
  mem_iff₀ := image_sumMap_mem A.mem_iff₀ B.mem_iff₀
  mem_iff₁ := image_sumMap_mem A.mem_iff₁ B.mem_iff₁
  ne a b := by
    rcases exists_inlV_or_inrV a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases exists_inlV_or_inrV b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [sumMap, sumCasesV_inlV, sumCasesV_inrV]
    · exact fun h => A.ne a b (strictMono_inlV.injective h)
    · exact inlV_ne_inrV _ _
    · exact (inlV_ne_inrV _ _).symm
    · exact fun h => B.ne a b (strictMono_inrV.injective h)
  notMem a b := by
    rcases exists_inlV_or_inrV a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases exists_inlV_or_inrV b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [sumMap, sumCasesV_inlV, sumCasesV_inrV] <;> intro h
    · refine A.notMem a b (image_inlV_mem.1 (?_ :
        ({A.ι₀ a, A.ι₁ b} : Finset _).image inlV ∈ (A.T.sum B.T).faces))
      rw [Finset.image_insert, Finset.image_singleton]
      exact h
    · exact inrV_notMem_of_inlV_mem h (a := A.ι₀ a) (b := B.ι₁ b) (by simp) (by simp)
    · exact inrV_notMem_of_inlV_mem h (a := A.ι₁ b) (b := B.ι₀ a) (by simp) (by simp)
    · refine B.notMem a b (image_inrV_mem.1 (?_ :
        ({B.ι₀ a, B.ι₁ b} : Finset _).image inrV ∈ (A.T.sum B.T).faces))
      rw [Finset.image_insert, Finset.image_singleton]
      exact h
  apply₀ y y' h := apply_sum A.strictMono₀.injective B.strictMono₀.injective A.mem_iff₀ B.mem_iff₀
    (fun a w hw => congrArg Sum.inl (A.apply₀ a w hw))
    (fun b w hw => congrArg Sum.inr (B.apply₀ b w hw)) (φ := (W.sum W').inEnd)
    (fun _ => rfl) (fun _ => rfl) y y' h
  apply₁ y y' h := apply_sum A.strictMono₁.injective B.strictMono₁.injective A.mem_iff₁ B.mem_iff₁
    (fun a w hw => congrArg Sum.inl (A.apply₁ a w hw))
    (fun b w hw => congrArg Sum.inr (B.apply₁ b w hw)) (φ := (W.sum W').outEnd)
    (fun _ => rfl) (fun _ => rfl) y y' h
where
  /-- The points over an end of a disjoint union. -/
  apply_sum {S R : Type} [TopologicalSpace S] [TopologicalSpace R] {S₁ : TriangulationB S}
      {S₂ : TriangulationB R} {U U' : Type} [TopologicalSpace U] [TopologicalSpace U']
      {R₁ : TriangulationB U} {R₂ : TriangulationB U'}
      {f : Fin R₁.numVertices → Fin S₁.numVertices} {g : Fin R₂.numVertices → Fin S₂.numVertices}
      (hfi : Injective f) (hgi : Injective g) (hf : ∀ s, s.image f ∈ S₁.faces ↔ s ∈ R₁.faces)
      (hg : ∀ s, s.image g ∈ S₂.faces ↔ s ∈ R₂.faces) {j₁ : U → S ⊕ R} {j₂ : U' → S ⊕ R}
      (hj₁ : ∀ (a : R₁.complex.stdRealization) (w : S₁.complex.stdRealization),
        (∀ v, w.1 (f v) = a.1 v) → (Sum.inl (S₁.toHomeomorph w) : S ⊕ R) = j₁ (R₁.toHomeomorph a))
      (hj₂ : ∀ (b : R₂.complex.stdRealization) (w : S₂.complex.stdRealization),
        (∀ v, w.1 (g v) = b.1 v) → (Sum.inr (S₂.toHomeomorph w) : S ⊕ R) = j₂ (R₂.toHomeomorph b))
      {φ : U ⊕ U' → S ⊕ R} (h₁ : ∀ x, φ (Sum.inl x) = j₁ x) (h₂ : ∀ x, φ (Sum.inr x) = j₂ x)
      (y : (R₁.sum R₂).complex.stdRealization) (y' : (S₁.sum S₂).complex.stdRealization)
      (h : ∀ v, y'.1 (sumMap f g v) = y.1 v) :
      (S₁.sum S₂).toHomeomorph y' = φ ((R₁.sum R₂).toHomeomorph y) := by
    rcases exists_point_of_part y with ⟨a, ha⟩ | ⟨b, hb⟩
    · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hfi
        (fun s hs => (hf s).2 hs) a
      have hwv : ∀ v, w.1 (f v) = a.1 v := fun v =>
        (congrFun hw _).trans (hfi.extend_apply _ _ v)
      rw [sum_apply_inlV a y ha, h₁, sum_apply_inlV w y' (TriangulationB.apply_eq_of_comp_eq
        (A := R₁) strictMono_inlV.injective hfi a w y' hwv fun v =>
          ((congrArg y'.1 (sumCasesV_inlV _ _ v)).symm.trans (h _)).trans (ha v))]
      exact hj₁ a w hwv
    · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hgi
        (fun s hs => (hg s).2 hs) b
      have hwv : ∀ v, w.1 (g v) = b.1 v := fun v =>
        (congrFun hw _).trans (hgi.extend_apply _ _ v)
      rw [sum_apply_inrV b y hb, h₂, sum_apply_inrV w y' (TriangulationB.apply_eq_of_comp_eq
        (A := R₂) strictMono_inrV.injective hgi b w y' hwv fun v =>
          ((congrArg y'.1 (sumCasesV_inrV _ _ v)).symm.trans (h _)).trans (hb v))]
      exact hj₂ b w hwv

end FullEndsTriangulation

end DefectTQFT
