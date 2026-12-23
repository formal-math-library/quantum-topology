/-
Fillings and their pairing under a change of colours with lifts.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.Pullback
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Monoidal
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.DGGPR.LawsHold

/-!
# Fillings under a change of colours

Let `G : B ⥤ C` be full and strict on objects, and let a symmetric monoidal functor on cobordisms
coloured by `B` give a closed one the number of its image.  On surfaces of `B` whose marks have
colours in the image of a section, where the fillings span and the cofillings separate, the maps
depend on the images only, and the space is that of the universal construction on the numbers in
`C` at the image of the surface.

## Main definitions

* `DefectTQFT.RT.Recolour.IsRep`: a space with vectors of the fillings of a surface is that of the
  universal construction.
* `DefectTQFT.RT.Recolour.IsLevel`: a section, with the finite set of colours where it serves.
* `DefectTQFT.RT.Recolour.liftSurface`: a surface with chosen colours over its colours.

## Main results

* `DefectTQFT.RT.Recolour.IsLevel.map_eq_of_image`: maps depend on the images only.
* `DefectTQFT.RT.Recolour.IsLevel.exists_isRep`: the spaces are those of the numbers in `C`.
-/

open CategoryTheory MonoidalCategory DGGPR Set RibbonGraphB
open scoped Manifold ContDiff TensorProduct
open LatticeConjectures.Skein (IsStrictOnObjects)

noncomputable section

universe w v u v' u'

namespace DefectTQFT.RT.Recolour

section Reps

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [MonoidalCategory C]
  [RightRigidCategory C]
  (val : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty → k)
  {S : DecoratedSurface C}

/-- The number of a chosen composite of a filling and a cofilling. -/
def pairing (M : DecoratedCobordism DecoratedSurface.empty S)
    (P : DecoratedCobordism S DecoratedSurface.empty) : k :=
  val (DecoratedCobordism.exists_isGluing M P).choose

/-- The space `V` with the vectors `f` of the fillings of `S` is that of the universal construction
of `val`: the vectors span, and a combination is zero when it pairs to zero with every
cofilling. -/
structure IsRep {V : ModuleCat.{w} k}
    (f : DecoratedCobordism DecoratedSurface.empty S → V) : Prop where
  /-- The vectors span. -/
  surjective : Function.Surjective (Finsupp.linearCombination k f)
  /-- The combinations that are zero. -/
  eq_zero_iff : ∀ a, Finsupp.linearCombination k f a = 0 ↔
    ∀ P, Finsupp.linearCombination k (pairing val · P) a = 0

variable {val} (hcongr : ∀ X X', X.IsDiffeomorphic X' → val X = val X')

include hcongr

omit [Field k] in
/-- A composite has the number of the chosen one. -/
theorem val_eq_pairing {M M' : DecoratedCobordism DecoratedSurface.empty S}
    {P P' : DecoratedCobordism S DecoratedSurface.empty} (hM : M.IsDiffeomorphic M')
    (hP : P.IsDiffeomorphic P') {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    (h : M.IsGluing P X) : val X = pairing val M' P' :=
  hcongr _ _ ((cobordismLaws C).gluing_congr _ _ _ _ _ _ hM hP h
    (DecoratedCobordism.exists_isGluing M' P').choose_spec)

/-- Diffeomorphic fillings have one vector. -/
theorem IsRep.congr {V : ModuleCat.{w} k} {f : DecoratedCobordism DecoratedSurface.empty S → V}
    (hf : IsRep val f) {M M' : DecoratedCobordism DecoratedSurface.empty S}
    (h : M.IsDiffeomorphic M') : f M = f M' := by
  have e := (hf.eq_zero_iff (Finsupp.single M 1 - Finsupp.single M' 1)).2 fun P => by
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, sub_eq_zero,
      one_smul, one_smul]
    exact val_eq_pairing hcongr h (DecoratedCobordism.isDiffeomorphic_refl P)
      (DecoratedCobordism.exists_isGluing M P).choose_spec
  rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, sub_eq_zero,
    one_smul, one_smul] at e
  exact e

omit hcongr

/-- The spaces of the universal construction at one surface are isomorphic by matching the
vectors. -/
theorem IsRep.exists_iso {V W : ModuleCat.{w} k}
    {f : DecoratedCobordism DecoratedSurface.empty S → V}
    {g : DecoratedCobordism DecoratedSurface.empty S → W} (hf : IsRep val f) (hg : IsRep val g) :
    ∃ e : V ≅ W, ∀ M, e.hom.hom (f M) = g M := by
  obtain ⟨e, he⟩ := exists_equiv_of_ker_eq _ _ hf.surjective hg.surjective
    (Submodule.ext fun a => (hf.eq_zero_iff a).trans (hg.eq_zero_iff a).symm)
  refine ⟨e.toModuleIso, fun M => ?_⟩
  have h := he (Finsupp.single M 1)
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h
  exact h

/-- Maps out of the space are determined on the vectors of fillings. -/
theorem IsRep.hom_ext {V W : ModuleCat.{w} k}
    {f : DecoratedCobordism DecoratedSurface.empty S → V} (hf : IsRep val f) {p q : V ⟶ W}
    (h : ∀ M, p.hom (f M) = q.hom (f M)) : p = q := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨a, rfl⟩ := hf.surjective x
  simp [Finsupp.linearCombination_apply, Finsupp.sum, h]

/-- Maps out of a product of two spaces are determined on products of vectors of fillings. -/
theorem IsRep.tensor_ext {T : DecoratedSurface C} {V V' W : ModuleCat.{w} k}
    {f : DecoratedCobordism DecoratedSurface.empty S → V}
    {g : DecoratedCobordism DecoratedSurface.empty T → V'} (hf : IsRep val f) (hg : IsRep val g)
    {p q : V ⊗ V' ⟶ W}
    (h : ∀ M M', p.hom (f M ⊗ₜ[k] g M') = q.hom (f M ⊗ₜ[k] g M')) : p = q := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  obtain ⟨a, rfl⟩ := hf.surjective x
  obtain ⟨b, rfl⟩ := hg.surjective y
  simp [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, h]

end Reps

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] {G : B ⥤ C}

/-- A marked point with a chosen colour over its colour. -/
def liftMark (s : C → B) {S : BordismB.ClosedOrientedManifold 2} (p : MarkedPoint C S) :
    MarkedPoint B S :=
  ⟨p.pt, p.positive, p.vec, p.vec_ne_zero, s p.colour⟩

/-- A surface with chosen colours over its colours. -/
def liftSurface (s : C → B) (S : DecoratedSurface C) : DecoratedSurface B where
  toExtendedSurface := S.toExtendedSurface
  marks := liftMark s '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    exact congrArg _ (S.injOn_pt hp hq h)

omit [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B] [MonoidalCategory C]
  [RightRigidCategory C] in
/-- The marks of a sum of surfaces with carried marks. -/
theorem marks_sum_surfaceWith [Category.{v} B] (G : B ⥤ C) {S T : DecoratedSurface B}
    {A : Set (MarkedPoint C S.surface)} (hA : A = mark G '' S.marks)
    {A' : Set (MarkedPoint C T.surface)} (hA' : A' = mark G '' T.marks) :
    @Eq (Set (MarkedPoint C (S.sum T).surface))
      ((surfaceWith G S A hA).sum (surfaceWith G T A' hA')).marks (mark G '' (S.sum T).marks) := by
  subst hA hA'
  exact marks_sum G S T

variable (G) in
/-- The colours of the marks are the chosen ones over colours in `T₀`. -/
def IsLifted (s : C → B) (T₀ : Set C) (S : DecoratedSurface B) : Prop :=
  ∀ p ∈ S.marks, p.colour = s (G.obj p.colour) ∧ G.obj p.colour ∈ T₀

omit [MonoidalCategory B] [RightRigidCategory B] [MonoidalCategory C] [RightRigidCategory C] in
/-- The empty surface is lifted. -/
theorem isLifted_empty (s : C → B) (T₀ : Set C) :
    IsLifted G s T₀ (DecoratedSurface.empty : DecoratedSurface B) :=
  fun _ hp => hp.elim

omit [MonoidalCategory B] [RightRigidCategory B] [MonoidalCategory C] [RightRigidCategory C] in
/-- A sum of lifted surfaces is lifted. -/
theorem IsLifted.sum {s : C → B} {T₀ : Set C} {S T : DecoratedSurface B}
    (hS : IsLifted G s T₀ S) (hT : IsLifted G s T₀ T) : IsLifted G s T₀ (S.sum T) := by
  rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  exacts [hS p hp, hT p hp]

variable {k : Type v} [Field k] {obj : DecoratedSurface B → ModuleCat.{v} k}

/-- A section of the colours such that on the surfaces lifted by it over colours in `T₀` the
fillings span and only zero is killed by all cofillings. -/
structure IsLevel (G : B ⥤ C)
    (map : ∀ {S T : DecoratedSurface B}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty) (s : C → B) (T₀ : Set C) : Prop where
  /-- The chosen colours lie over the colours. -/
  obj_section : ∀ c, G.obj (s c) = c
  /-- The fillings span. -/
  span_eq_top : ∀ S, IsLifted G s T₀ S → Submodule.span k (Set.range fun
    M : DecoratedCobordism DecoratedSurface.empty S => fillingVector map ε M) = ⊤
  /-- Only zero is killed by all cofillings. -/
  eq_zero_of_forall : ∀ S, IsLifted G s T₀ S → ∀ x : obj S,
    (∀ N : DecoratedCobordism S DecoratedSurface.empty, (map N).hom x = 0) → x = 0

variable {map : ∀ {S T : DecoratedSurface B}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty} {s : C → B} {T₀ : Set C}

section Surfaces

variable (hl : IsLevel G map ε s T₀)

include hl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The marks of a surface are those carried from the lifted one. -/
theorem IsLevel.marks_liftSurface (S : DecoratedSurface C) :
    @Eq (Set (MarkedPoint C (liftSurface s S).surface)) S.marks
      (mark G '' (liftSurface s S).marks) := by
  show S.marks = mark G '' (liftMark s '' S.marks)
  rw [image_image]
  refine Eq.symm ((image_congr fun p _ => ?_).trans (image_id _))
  obtain ⟨pt, pos, vec, hvec, col⟩ := p
  simp [mark, liftMark, hl.obj_section]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The lifted surface is lifted. -/
theorem IsLevel.isLifted_liftSurface {S : DecoratedSurface C}
    (hS : MarkedPoint.colour '' S.marks ⊆ T₀) : IsLifted G s T₀ (liftSurface s S) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨(congrArg s (hl.obj_section p.colour)).symm,
    (hl.obj_section p.colour).symm ▸ hS (mem_image_of_mem _ hp)⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Maps out of a lifted surface are determined on vectors of fillings. -/
theorem IsLevel.hom_ext {S : DecoratedSurface B} (hS : IsLifted G s T₀ S) {W : ModuleCat.{v} k}
    {p q : obj S ⟶ W}
    (h : ∀ M, p.hom (fillingVector map ε M) = q.hom (fillingVector map ε M)) : p = q := by
  refine ModuleCat.hom_ext (LinearMap.ext_on (hl.span_eq_top S hS) ?_)
  rintro _ ⟨M, rfl⟩
  exact h M

end Surfaces

variable {μ : ∀ S T : DecoratedSurface B, obj S ⊗ obj T ≅ obj (S.sum T)}
  (hG : IsStrictOnObjects G) (hZ : IsGraphFunctor obj map μ ε)
  {val : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty → k}
  (hcongr : ∀ X X', X.IsDiffeomorphic X' → val X = val X')
  (hval : ∀ N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface B)
    DecoratedSurface.empty, ε.hom ≫ map N ≫ ε.inv =
      val (cobordism hG N (marks_empty G) (marks_empty G)) • 𝟙 (𝟙_ (ModuleCat.{v} k)))

include hZ hval

omit hval in
/-- Composites carry vectors of fillings to vectors of composites. -/
theorem map_fillingVector {S T : DecoratedSurface B}
    {M : DecoratedCobordism DecoratedSurface.empty S} {N : DecoratedCobordism S T}
    {X : DecoratedCobordism DecoratedSurface.empty T} (h : M.IsGluing N X) :
    (map N).hom (fillingVector map ε M) = fillingVector map ε X := by
  simp only [fillingVector, hZ.map_comp M N X h]
  rfl

omit hZ in
/-- The vector of a closed cobordism is its number. -/
theorem inv_fillingVector (N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface B)
    DecoratedSurface.empty) :
    ε.inv.hom (fillingVector map ε N) =
      val (cobordism hG N (marks_empty G) (marks_empty G)) := by
  have h := congrArg (fun q : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ _ => q.hom (1 : k)) (hval N)
  simpa [fillingVector] using h

variable [G.Full] (hl : IsLevel G map ε s T₀)

include hcongr hl

omit [G.Full] in
/-- **Maps depend on the images only**, between lifted surfaces. -/
theorem IsLevel.map_eq_of_image {S T : DecoratedSurface B} (hS : IsLifted G s T₀ S)
    (hT : IsLifted G s T₀ T) {A : Set (MarkedPoint C S.surface)} (hA : A = mark G '' S.marks)
    {A' : Set (MarkedPoint C T.surface)} (hA' : A' = mark G '' T.marks)
    {N N' : DecoratedCobordism S T}
    (h : (cobordism hG N hA hA').IsDiffeomorphic (cobordism hG N' hA hA')) : map N = map N' := by
  refine hl.hom_ext hS fun M => ?_
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M N
  obtain ⟨X', hX'⟩ := DecoratedCobordism.exists_isGluing M N'
  rw [map_fillingVector hZ hX, map_fillingVector hZ hX', ← sub_eq_zero]
  refine hl.eq_zero_of_forall T hT _ fun Q => ?_
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing X Q
  obtain ⟨Y', hY'⟩ := DecoratedCobordism.exists_isGluing X' Q
  have hinj : Function.Injective ε.inv.hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [map_sub, sub_eq_zero, map_fillingVector hZ hY, map_fillingVector hZ hY']
  refine hinj ((inv_fillingVector hG hval Y).trans
    (Eq.trans ?_ (inv_fillingVector hG hval Y').symm))
  have hd := (cobordismLaws C).gluing_congr _ _ _ _ _ _
    (DecoratedCobordism.isDiffeomorphic_refl _) h
    (isGluing hG hX (hA := marks_empty G) (hB := hA) (hC := hA'))
    (isGluing hG hX' (hA := marks_empty G) (hB := hA) (hC := hA'))
  exact hcongr _ _ ((cobordismLaws C).gluing_congr _ _ _ _ _ _ hd
    (DecoratedCobordism.isDiffeomorphic_refl _)
    (isGluing hG hY (hA := marks_empty G) (hB := hA') (hC := marks_empty G))
    (isGluing hG hY' (hA := marks_empty G) (hB := hA') (hC := marks_empty G)))

/-- **The space of a lifted surface is that of the numbers at its image**, a filling in `C` having
the vector of any filling over it. -/
theorem IsLevel.exists_isRep {S : DecoratedSurface B} (hS : IsLifted G s T₀ S)
    {A : Set (MarkedPoint C S.surface)} (hA : A = mark G '' S.marks) :
    ∃ f : DecoratedCobordism DecoratedSurface.empty (surfaceWith G S A hA) → obj S,
      IsRep val f ∧ ∀ (N : DecoratedCobordism DecoratedSurface.empty S) M,
        (cobordism hG N (marks_empty G) hA).IsDiffeomorphic M → f M = fillingVector map ε N := by
  have hempty : ∀ p ∈ (DecoratedSurface.empty : DecoratedSurface B).marks,
      p.colour = s (G.obj p.colour) := fun _ hp => hp.elim
  have hin : ∀ M : DecoratedCobordism DecoratedSurface.empty (surfaceWith G S A hA),
      ∃ N : DecoratedCobordism DecoratedSurface.empty S,
        (cobordism hG N (marks_empty G) hA).IsDiffeomorphic M :=
    exists_lift_of_section hG hl.obj_section hempty (fun p hp => (hS p hp).1) (marks_empty G) hA
  have hout : ∀ P : DecoratedCobordism (surfaceWith G S A hA) DecoratedSurface.empty,
      ∃ Q : DecoratedCobordism S DecoratedSurface.empty,
        (cobordism hG Q hA (marks_empty G)).IsDiffeomorphic P :=
    exists_lift_of_section hG hl.obj_section (fun p hp => (hS p hp).1) hempty hA (marks_empty G)
  choose lift hlift using hin
  have heq : ∀ N M, (cobordism hG N (marks_empty G) hA).IsDiffeomorphic M →
      fillingVector map ε (lift M) = fillingVector map ε N := fun N M h => by
    exact congrArg (fun f : obj _ ⟶ obj S => (ε.hom ≫ f).hom (1 : k))
      (hl.map_eq_of_image hG hZ hcongr hval (isLifted_empty s T₀) hS (marks_empty G) hA
        ((hlift M).trans h.symm))
  have hpair : ∀ (M) (Q : DecoratedCobordism S DecoratedSurface.empty) P,
      (cobordism hG Q hA (marks_empty G)).IsDiffeomorphic P →
        ε.inv.hom ((map Q).hom (fillingVector map ε (lift M))) = pairing val M P := by
    intro M Q P hQ
    obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing (lift M) Q
    rw [map_fillingVector hZ hY, inv_fillingVector hG hval Y]
    exact val_eq_pairing hcongr (hlift M) hQ
      (isGluing hG hY (hA := marks_empty G) (hB := hA) (hC := marks_empty G))
  refine ⟨fun M => fillingVector map ε (lift M), ⟨?_, fun a => ⟨fun h P => ?_, fun h => ?_⟩⟩, heq⟩
  · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff,
      ← hl.span_eq_top S hS, Submodule.span_le]
    rintro _ ⟨N, rfl⟩
    exact Submodule.subset_span ⟨_, heq N _ (DecoratedCobordism.isDiffeomorphic_refl _)⟩
  · obtain ⟨Q, hQ⟩ := hout P
    have h0 := congrArg (fun x => ε.inv.hom ((map Q).hom x)) h
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero,
      smul_eq_mul] at h0 ⊢
    simpa only [hpair _ Q P hQ] using h0
  · refine hl.eq_zero_of_forall S hS _ fun Q => ?_
    have h0 := h (cobordism hG Q hA (marks_empty G))
    refine ((ModuleCat.mono_iff_injective ε.inv).1 inferInstance) ?_
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero,
      smul_eq_mul] at h0 ⊢
    simpa only [hpair _ Q _ (DecoratedCobordism.isDiffeomorphic_refl _)] using h0

end DefectTQFT.RT.Recolour

end
