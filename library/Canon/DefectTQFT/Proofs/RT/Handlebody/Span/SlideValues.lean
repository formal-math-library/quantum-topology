/-
The middle surfaces with simple colours span.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.Slide
import Canon.DefectTQFT.Proofs.RT.Surgery.Data
import Canon.DGGPR.Proofs.ClosedInvariant.Trade
import Canon.DGGPR.Proofs.ClosedInvariant.TradeLaw
import Canon.DGGPR.Proofs.Local.Substitution
import Canon.DGGPR.Proofs.Local.VectorLinearity
import Canon.DGGPR.Proofs.Spanning.Setting
import Canon.DGGPR.Proofs.Universal.Spanning
import Canon.Lemmas.CategoryTheory.RightDualMonoidal
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lyubashenko.Proofs.Bichrome.Generator

/-!
# Simple colours on the middle surface

The trade of a band beside a unit mark replaces the cylinder by a coupon on the core, the coupon
is a combination of pairs through simple objects, and each pair slides round the core to a
multiple of the core of that simple colour.  So the middle surfaces with simple colours at the
two centres span.

## Main results

* `DGGPR.Spanning.IsCubeFamily.sum_mul_value_whiskerRight_eq_zero`.
* `DefectTQFT.RT.exists_spansBeside_middle`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Function
open DGGPR.Universal Canon.SpinTQFT

noncomputable section

universe w' w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k] {L : CobordismLaws C}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X')

/-- **A relation of all closed cube families holds beside every surface.** -/
theorem IsCubeFamily.sum_mul_value_whiskerRight_eq_zero {ι : Type w'} [Fintype ι]
    {X Y : FreeMonoidalCategory (C × Bool)} {E : ι → RibbonDiagramB C X Y}
    {S T : DecoratedSurface C} {W : ι → DecoratedCobordism S T} (h : IsCubeFamily W E)
    (hW : ∀ i, (W i).IsAdmissible) (c : ι → k)
    (hclosed : ∀ V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, IsCubeFamily V E → (∀ i, (V i).IsAdmissible) →
        ∑ i, c i * Z (V i) = 0)
    (B : Cob L) (x : 𝟙_ (Cob L) ⟶ (⟨S⟩ : Cob L) ⊗ B) (y : (⟨T⟩ : Cob L) ⊗ B ⟶ 𝟙_ (Cob L)) :
    ∑ i, c i * value hcongr
      (x ≫ (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) (W i) (hW i) ▷ B) ≫ y) = 0 := by
  obtain ⟨M, hM, rfl⟩ := Cob.exists_homMk x
  obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk y
  let I := Cob.cylinder L (SurfaceIso.refl B.surface)
  let U := fun i => Cob.union L ⟨W i, hW i⟩ I
  let V := fun i => Cob.glue (Cob.glue ⟨M, hM⟩ (U i)) ⟨N, hN⟩
  have hU := h.union_left (N := I.1) (V := fun i => (U i).1)
    fun i => Cob.isDisjointUnion_union (L := L) ⟨W i, hW i⟩ I
  have hMU := hU.glued_right (V := fun i => (Cob.glue ⟨M, hM⟩ (U i)).1)
    fun i => Cob.isGluing_glue ⟨M, hM⟩ (U i)
  have hV := hMU.glued_left (V := fun i => (V i).1)
    fun i => Cob.isGluing_glue (Cob.glue ⟨M, hM⟩ (U i)) ⟨N, hN⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (hclosed (fun i => (V i).1) hV fun i => (V i).2)
  rw [← Category.assoc]
  rfl

end DGGPR.Spanning

namespace DefectTQFT.RT

open DGGPR DGGPR.Spanning TensorCat

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [TensorCat.IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Field k] [IsAlgClosed k] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  [TensorCat.IsFusion k C] in
/-- The object of a signed unit is the unit. -/
theorem nonempty_signedObj_iso_unit {P : C} (e : P ≅ 𝟙_ C) (b : Bool) :
    Nonempty (RibbonDiagramB.signedObj (P, b) ≅ 𝟙_ C) := by
  cases b
  · exact ⟨(rightDualIso (inferInstance : ExactPairing P (Pᘁ : C))
      (exactPairingCongrLeft e : ExactPairing P (𝟙_ C)))⟩
  · exact ⟨e⟩

omit [Field k] [IsAlgClosed k] [MonoidalPreadditive C] [BraidedCategory C]
  [RigidCategory C] [TensorCat.IsFusion k C] [Preadditive C] in
/-- Beside an object isomorphic to the unit every endomorphism comes from one of the first
factor. -/
theorem exists_eq_whiskerRight {G P : C} (e : P ≅ 𝟙_ C) (f : G ⊗ P ⟶ G ⊗ P) :
    ∃ g : G ⟶ G, f = g ▷ P := by
  refine ⟨(ρ_ G).inv ≫ G ◁ e.inv ≫ f ≫ G ◁ e.hom ≫ (ρ_ G).hom, ?_⟩
  have h : ∀ g : G ⟶ G, g ▷ P = G ◁ e.hom ≫ (ρ_ G).hom ≫ g ≫ (ρ_ G).inv ≫ G ◁ e.inv := fun g => by
    rw [← MonoidalCategory.rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc,
      ← whisker_exchange, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id]
    simp
  rw [h]
  simp

open scoped Manifold in
/-- **The middle surfaces with simple colours span**, for a band beside a mark of unit colour. -/
theorem exists_spansBeside_middle (d : SurgeryData k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ)
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hZ : IsInvariantExtension θ d.hF d.Λ d.t D (TensorCat.gaussSum k θ (-1)) Z)
    [Fintype (TensorCat.SimpleClass C)] {S : DecoratedSurface C} {B : BandSurgery S}
    {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {c : γ.CutAndCap}
    (K : B.LevelCut c) (hc : c.band = B.band) (e : B.mark.colour ≅ 𝟙_ C) :
    ∃ g : ∀ a : TensorCat.SimpleClass C,
        (⟨K.middle hc a.out⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩,
      SpansBeside (value hZ.congr) g := by
  have hne : TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) ≠ 0 := by
    rw [d.hd]; exact d.hd0
  have hD' : D ^ 2 = TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) := hD.trans d.hd.symm
  obtain ⟨G, -, -, hepi, -⟩ := Lyubashenko.Bichrome.exists_generator d.hC d.hF
  obtain ⟨f, z, δ, hlaw⟩ := hZ.exists_trade_law d.hC d.h1 d.hθ d.hu d.hm d.hε d.hθF d.hΛ d.hΛi
    d.hdp d.hdm hne hD' d.ht hepi (B.mark.colour, B.mark.positive) (d.projective _)
  obtain ⟨P⟩ := nonempty_signedObj_iso_unit e B.mark.positive
  obtain ⟨g, hg⟩ := exists_eq_whiskerRight P
    (show G ⊗ RibbonDiagramB.signedObj (B.mark.colour, B.mark.positive) ⟶ _ from f)
  obtain ⟨dec⟩ := TensorCat.nonempty_decomposition_out k (C := C) G
  obtain ⟨V, A, lower, upper, W, τ, σ, ψ, χ, U, graph, rest, hV, hfam, hslide, hlu, hW, hcyl,
      htr, hleft⟩ := K.exists_slideFamilies hc f (fun a : TensorCat.SimpleClass C => a.out)
    dec.idx dec.π (fun j => dec.ι j ≫ g)
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hschur : ∀ j, ∃ s : k, (dec.ι j ≫ g) ≫ dec.π j = s • 𝟙 (dec.idx j).out := fun j =>
    endomorphism_simple_eq_smul_id k _ |>.imp fun _ h => h.symm
  choose s hs using hschur
  have hp : Projective (B.mark.colour) := d.projective _
  -- the coupon is a combination of pairs
  have hfamc : ∀ (B' : Cob (cobordismLaws C)) (x : 𝟙_ _ ⟶ (⟨S⟩ : Cob (cobordismLaws C)) ⊗ B')
      (y : (⟨S⟩ : Cob (cobordismLaws C)) ⊗ B' ⟶ 𝟙_ _),
      value hZ.congr (x ≫ (Cob.homMk (S := ⟨S⟩) (T := ⟨S⟩) (V none) (hV none) ▷ B') ≫ y) =
        ∑ j, value hZ.congr
          (x ≫ (Cob.homMk (S := ⟨S⟩) (T := ⟨S⟩) (V (some j)) (hV (some j)) ▷ B') ≫ y) := by
    intro B' x y
    have h := hfam.sum_mul_value_whiskerRight_eq_zero hZ.congr hV
      (fun o : Option (Fin dec.n) => o.elim (1 : k) fun _ => -1) (fun V' hV' hA =>
        hZ.sum_mul_eq_zero_of_isCubeFamily d.hC d.h1 d.hθ d.hu d.hm d.hε d.hΛi d.ht
          ⟨_, List.mem_append_left _ (List.mem_cons_self ..), d.projective _⟩ _ ?_ hV' hA) B' x y
    · rw [Fintype.sum_option] at h
      simpa [Option.elim, add_neg_eq_zero] using h
    · rw [Fintype.sum_option]
      change (1 : k) • (show G ⊗ RibbonDiagramB.signedObj (B.mark.colour, B.mark.positive) ⟶
          G ⊗ RibbonDiagramB.signedObj (B.mark.colour, B.mark.positive) from f) +
        ∑ j, (-1 : k) • (((((dec.π j ≫ 𝟙 (dec.idx j).out) ≫ 𝟙 (dec.idx j).out) ≫
            𝟙 (dec.idx j).out) ≫ 𝟙 (dec.idx j).out ≫ 𝟙 (dec.idx j).out ≫ 𝟙 (dec.idx j).out ≫
              dec.ι j ≫ g) ⊗ₘ 𝟙 (RibbonDiagramB.signedObj (B.mark.colour, B.mark.positive))) = 0
      rw [hg]
      simp only [one_smul, neg_one_smul, Category.comp_id, Category.id_comp, tensorHom_id,
        Finset.sum_neg_distrib, add_neg_eq_zero, ← sum_whiskerRight]
      simp only [← Category.assoc, ← Preadditive.sum_comp, dec.total, Category.id_comp]
  -- each pair slides to a multiple of the core
  have hone : ∀ (j : Fin dec.n) (B' : Cob (cobordismLaws C))
      (x : 𝟙_ _ ⟶ (⟨S⟩ : Cob (cobordismLaws C)) ⊗ B')
      (y : (⟨S⟩ : Cob (cobordismLaws C)) ⊗ B' ⟶ 𝟙_ _),
      value hZ.congr
          (x ≫ (Cob.homMk (S := ⟨S⟩) (T := ⟨S⟩) (V (some j)) (hV (some j)) ▷ B') ≫ y) =
        s j * value hZ.congr (x ≫ ((Cob.homMk (S := ⟨S⟩) (T := ⟨_⟩) (lower (dec.idx j))
          (hlu _).1 ≫
            Cob.homMk (S := ⟨_⟩) (T := ⟨S⟩) (upper (dec.idx j)) (hlu _).2.1) ▷ B') ≫ y) := by
    intro j B' x y
    obtain ⟨hl, hu, hgl⟩ := hlu (dec.idx j)
    have hadm : ∀ i, (![V (some j), A (dec.idx j)] i).IsAdmissible :=
      Fin.forall_fin_two.2 ⟨hV _, hgl.isAdmissible hl hu⟩
    have h := (hslide j).sum_mul_value_whiskerRight_eq_zero hZ.congr hadm ![1, -s j]
      (fun V' hV' hA => hZ.sum_mul_eq_zero_of_isCubeFamily d.hC d.h1 d.hθ d.hu d.hm d.hε d.hΛi
        d.ht ⟨_, List.mem_append_left _ (List.mem_cons_self ..), d.projective _⟩ _ ?_ hV' hA)
      B' x y
    · rw [Fin.sum_univ_two] at h
      rw [Cob.homMk_comp hl hu (hgl.isAdmissible hl hu) hgl]
      simpa [← sub_eq_add_neg, sub_eq_zero] using h
    · rw [Fin.sum_univ_two]
      change (1 : k) • (((dec.ι j ≫ g) ≫ 𝟙 G) ≫ 𝟙 G ≫ dec.π j) +
        (-s j) • 𝟙 (dec.idx j).out = 0
      simp only [one_smul, neg_smul, Category.comp_id, Category.id_comp, hs j, add_neg_cancel]
  refine ⟨fun a => Cob.homMk (S := ⟨K.middle hc a.out⟩) (T := ⟨S⟩) (upper a) (hlu a).2.1,
    fun B' => eq_top_iff.2 (Canon.universalSpace.span_vector.ge.trans (Submodule.span_le.2 ?_))⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨t, ht⟩ := htr.exists_value_whiskerRight_eq hZ.mul hlaw hZ.congr hleft (hV none) hW B' x
  have hvec : Space.vector (value hZ.congr) x = ∑ j, (t * s j) • Space.map
      (Cob.homMk (S := ⟨K.middle hc (dec.idx j).out⟩) (T := ⟨S⟩) (upper (dec.idx j))
        (hlu _).2.1 ▷ B')
      (Space.vector (value hZ.congr) (x ≫ Cob.homMk (S := ⟨S⟩) (T := ⟨K.middle hc (dec.idx j).out⟩)
        (lower (dec.idx j)) (hlu _).1 ▷ B')) := by
    refine Space.ext_evaluate fun y => ?_
    have hid : value hZ.congr (x ≫ y) =
        value hZ.congr (x ≫ (Cob.homMk (S := ⟨S⟩) (T := ⟨S⟩) W hW ▷ B') ≫ y) := by
      rw [← Cob.ofIso_eq_homMk (L := cobordismLaws C) (S := ⟨S⟩) (T := ⟨S⟩) (SurfaceIso.refl S)
        hW hcyl]
      show _ = value hZ.congr (x ≫ (𝟙 (⟨S⟩ : Cob (cobordismLaws C)) ▷ B') ≫ y)
      rw [id_whiskerRight, Category.id_comp]
    simp [hid, ht, hfamc, hone, Finset.mul_sum, comp_whiskerRight, mul_assoc]
  rw [SetLike.mem_coe]
  show Space.vector (value hZ.congr) x ∈ _
  rw [hvec]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (dec.idx j) ⟨_, rfl⟩)

end DefectTQFT.RT

end
