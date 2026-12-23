/-
Realisations of simplicial objects of sections whose values are split.
-/
import Canon.InfinityCat.SplitSimplicialObject
import Canon.Lemmas.InfinityCat.Monadicity.SplitAbsolute
import Canon.Lemmas.InfinityCat.Monadicity.SplitInvariance
import Canon.Lemmas.InfinityCat.RelativeColimitTransport
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Realisations of simplicial objects whose values are split

Colimits of split simplicial objects are preserved by every functor, so the colimit cocones on
split simplicial objects in the fibres of a coCartesian fibration are kept by transports and are
initial over their diagrams.  A simplicial object of sections sending given edges to coCartesian edges all
whose values are split therefore has a colimit, computed value by value (Lurie, *Higher algebra*,
Propositions 3.2.3.1 and 4.7.3.5).

## Main results

* `FieldTheoryResults.DefectTriple.isColimitCocone_fullSections_of_values`
* `FieldTheoryResults.DefectTriple.exists_isColimitCocone_fullSections_of_split_values`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.relativeCones

noncomputable section

namespace FieldTheoryResults.DefectTriple

section Fibration

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- A cone whose cocone in the fibre is a colimit cocone on a split simplicial object. -/
abbrev IsSplitColimitInFibre (z : (relativeCones q (NDelta.{u} 1)) _⦋0⦌) : Prop :=
  ∀ (s : S _⦋0⦌) (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}))
    (x : (fibre q s : SSet.{u}) _⦋0⦌), h ≫ (fibre q s).ι = coneAt z → x.1 = apexAt z →
      IsColimitCocone h x ∧ IsSplitSimplicialObject (ι₀ ≫ h)

variable [Quasicategory S]

/-- **Transports keep colimit cocones on split simplicial objects.** -/
theorem isSplitColimitInFibre_of_isCoCartesianPath (hq : IsCoCartesianFibration q)
    (c : Δ[1] ⟶ relativeCones q (NDelta.{u} 1)) (hc : IsCoCartesianPath c)
    (h₀ : IsSplitColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 0))) :
    IsSplitColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  have := hq.1
  intro t h x hh hx
  refine ⟨isColimitInFibre_of_isCoCartesianPath_of_map hq c hc (fun f k y hk hy => ?_)
    t h x hh hx, ?_⟩
  · obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor f
    exact ⟨F, hF, (h₀ _ k y hk hy).1.comp_of_isSplit (h₀ _ k y hk hy).2 F⟩
  let f : Δ[1] ⟶ S := apex c ≫ q
  let s : S _⦋0⦌ := f.app _ (stdSimplex.obj₀Equiv.symm 0)
  obtain rfl : t = f.app _ (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← (vertex_mem_fibre_iff q t x.1).1 x.2, hx]
    rfl
  let fe : Edge s (f.app _ (stdSimplex.obj₀Equiv.symm 1)) := Edge.mk (SSet.yonedaEquiv f)
    ((yonedaEquiv_symm_app_zero _).symm.trans (by rw [Equiv.symm_apply_apply]))
    ((yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply]))
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor fe
  have hc₀ : coneAt (c.app _ (stdSimplex.obj₀Equiv.symm 0)) ≫ q = SSet.const s := by
    rw [coneAt_app, Category.assoc, cone_comp, ← Category.assoc, whiskerRight_fst,
      Category.assoc, lift_snd_assoc, const_comp, comp_const]
  let k₀ : NDelta.{u} 1 ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hc₀)
  let x₀ : (fibre q s : SSet.{u}) _⦋0⦌ :=
    ⟨apexAt (c.app _ (stdSimplex.obj₀Equiv.symm 0)), (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  obtain ⟨hk, W, hW⟩ := h₀ s k₀ x₀ (Subcomplex.lift_ι _ _) rfl
  obtain ⟨M, -, hMinv, -, hM₀, hM₁, -⟩ := exists_homotopy_of_isCoCartesianPath hq c hc fe rfl hF
    (Subcomplex.lift_ι _ _) (x₀ := x₀) rfl hk.1 hh hx
  refine IsSplitSimplicialObject.of_areNaturallyEquivalent (U := ι₀ ≫ k₀ ≫ F) ⟨W ≫ F, ?_⟩ ?_
  · exact (Category.assoc _ W F).symm.trans ((congrArg (· ≫ F) hW).trans (Category.assoc _ _ _))
  · have e : AreNaturallyEquivalent h (k₀ ≫ F) := ⟨M, hM₀, hM₁, hMinv⟩
    exact e.comp_left ι₀

/-- **A colimit cocone on a split simplicial object in a fibre is initial over its diagram.** -/
theorem isInitialOver_of_isSplitColimitInFibre (hq : IsCoCartesianFibration q)
    (z : (relativeCones q (NDelta.{u} 1)) _⦋0⦌) (hz : IsSplitColimitInFibre z) :
    IsInitialOver (toDiagrams q (NDelta.{u} 1)) z :=
  isInitialOver_toDiagrams hq z fun a ha hpath s h x hh hx =>
    (isSplitColimitInFibre_of_isCoCartesianPath hq a hpath (ha ▸ hz) s h x hh hx).1

omit [Quasicategory S] in
/-- A diagram that is split in its fibre has a colimit cocone there. -/
theorem exists_isSplitColimitInFibre (hq : IsCoCartesianFibration q)
    (d : K ⟶ relativeDiagrams q (NDelta.{u} 1)) (k : K _⦋0⦌) {s : S _⦋0⦌}
    (U : NDelta.{u} 1 ⟶ (fibre q s : SSet.{u})) (hU : IsSplitSimplicialObject U)
    (hd : lift (𝟙 _) (SSet.const k) ≫ relativeDiagrams.diagram d = U ≫ (fibre q s).ι)
    (hb : (relativeDiagrams.base d).app _ k = s) :
    ∃ z, (toDiagrams q _).app _ z = d.app _ k ∧ IsSplitColimitInFibre z := by
  have := hq.1
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨W, hW⟩ := id hU
  obtain ⟨h, h₀, x, hh⟩ : ∃ h, ι₀ ≫ h = U ∧ ∃ x, IsColimitCocone h x :=
    let ⟨h, h₀, hh, _⟩ := exists_isColimitCocone_of_split U W hW
    ⟨h, h₀, _, hh⟩
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨c, hcone, hapex⟩ := relativeCones.exists_hom (p := q) (L := NDelta.{u} 1) (T := Δ[0])
    (fst _ Δ[0] ▷ Δ[1] ≫ h ≫ (fibre q s).ι) (SSet.const x.1)
    (by
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, hx, const_comp, comp_const, comp_const]
      rfl)
    (by
      simp only [Category.assoc, fibre_ι_comp, comp_const, const_comp]
      rw [(vertex_mem_fibre_iff q s x.1).1 x.2])
  have hcd : c ≫ toDiagrams q _ = SSet.const k ≫ d := by
    refine relativeDiagrams.hom_ext ?_ ?_
    · rw [diagram_comp_toDiagrams, hcone, ι₀_comp_assoc, ← Category.assoc ι₀, h₀, ← hd,
        relativeDiagrams.diagram_natural, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
      ext m ⟨l, t⟩
      rfl
    · rw [base_comp_toDiagrams, hapex, relativeDiagrams.base, Category.assoc, const_comp,
        const_comp]
      exact congrArg SSet.const (((vertex_mem_fibre_iff q s x.1).1 x.2).trans hb.symm)
  have hz : coneAt (c.app _ pt) = h ≫ (fibre q s).ι := by
    rw [coneAt_app, hcone, ← comp_whiskerRight_assoc, lift_fst]
    ext m ⟨l, t⟩
    rfl
  have hza : apexAt (c.app _ pt) = x.1 :=
    (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ X => φ.app _ pt) hapex).trans (SSet.const_app_vertex _ _)
  refine ⟨c.app _ pt, ?_, fun s' h' x' hh' hx' => ?_⟩
  · exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ relativeDiagrams q (NDelta.{u} 1) => φ.app _ pt)
      hcd).trans (congrArg (d.app _) (SSet.const_app_vertex k pt))
  · obtain rfl : s = s' := by
      rw [← (vertex_mem_fibre_iff q s x.1).1 x.2, ← hza, ← hx']
      exact (vertex_mem_fibre_iff q s' x'.1).1 x'.2
    obtain rfl : h' = h := (cancel_mono (fibre q s).ι).1 (hh'.trans hz)
    obtain rfl : x' = x := Subtype.ext (hx'.trans hza)
    exact ⟨hh, h₀.symm ▸ hU⟩

end Fibration

variable {C V S : SSet.{u}} [Quasicategory S] {p : C ⟶ S} {q : V ⟶ S}
  {P : Set (((ihom C).obj V) _⦋0⦌)}

/-- **A cocone of sections is a colimit cocone** when its values are colimit
cocones on split simplicial objects. -/
theorem isColimitCocone_fullSections_of_values (hq : IsCoCartesianFibration q)
    {h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (fullSections q p P : SSet.{u})}
    {x : (fullSections q p P : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hsplit : ∀ c, IsSplitSimplicialObject (ι₀ ≫ h ≫ fullSectionsValue q p P c))
    (hcol : ∀ c, IsColimitCocone (h ≫ fullSectionsValue q p P c) ((fullSectionsValue q p P c).app _ x)) :
    IsColimitCocone h x := by
  let inc : (fullSections q p P : SSet.{u}) ⟶ (sections q p : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  have hsec : IsColimitCocone (h ≫ inc) (inc.app _ x) := by
    refine isColimitCocone_sections (ι₁_comp_comp_eq_const inc hx) fun c z hz hza => ?_
    refine isInitialOver_of_isSplitColimitInFibre hq z fun s h' x' hh' hx' => ?_
    have hza' : apexAt z = ((fullSectionsValue q p P c).app _ x).1 := by
      refine hza.trans ?_
      rw [show (inc.app _ x).1 = (sections q p).ι.app _ (inc.app _ x) from rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact congrArg ((MonoidalClosed.uncurry (sections q p).ι).app (op ⦋0⦌))
        (Prod.ext (SSet.const_app_vertex c (inc.app _ x)).symm
          (SSet.const_app_vertex (inc.app _ x) c))
    obtain rfl : p.app _ c = s := by
      rw [← (vertex_mem_fibre_iff q s x'.1).1 x'.2, hx', hza']
      exact ((vertex_mem_fibre_iff q _ _).1 ((fullSectionsValue q p P c).app _ x).2).symm
    obtain rfl : h' = h ≫ fullSectionsValue q p P c := by
      rw [← cancel_mono (fibre q (p.app _ c)).ι, hh', hz]
      ext m y
      rfl
    obtain rfl : x' = (fullSectionsValue q p P c).app _ x := Subtype.ext (hx'.trans hza')
    exact ⟨hcol c, by simpa only [Category.assoc] using hsplit c⟩
  let Q : Set ((sections q p : SSet.{u}) _⦋0⦌) :=
    Subtype.val ⁻¹' P
  let iso : (InfinityCat.fullSubcomplex (sections q p : SSet.{u}) Q : SSet.{u}) ≅ fullSections q p P :=
    { hom := Subcomplex.lift ((InfinityCat.fullSubcomplex _ Q).ι ≫ (sections q p).ι) (by
        rintro m _ ⟨y, rfl⟩
        exact ⟨y.1.2, fun f => y.2 f⟩)
      inv := Subcomplex.lift inc (by
        rintro m _ ⟨y, rfl⟩
        exact fun f => y.2.2 f) }
  have e : IsColimitCocone ((h ≫ iso.inv) ≫ iso.hom) (iso.hom.app _ (iso.inv.app _ x)) :=
    (isColimitCocone_of_comp_fullSubcomplex_ι (h ≫ iso.inv) (iso.inv.app _ x) hsec).comp_iso iso
  rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_app_apply] at e

/-- **A simplicial object of sections whose values are split has a colimit**,
computed value by value. -/
theorem exists_isColimitCocone_fullSections_of_split_values (hq : IsCoCartesianFibration q)
    {E : Set (C _⦋1⦌)} (hP : ∀ v ∈ (sections q p).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv C V).symm v).app _ e)))
    (U : SimplicialObjectIn (fullSections q p P : SSet.{u}))
    (hU : ∀ c, IsSplitSimplicialObject (U ≫ fullSectionsValue q p P c)) :
    ∃ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (fullSections q p P : SSet.{u}))
      (x : (fullSections q p P : SSet.{u}) _⦋0⦌), ι₀ ≫ h = U ∧ IsColimitCocone h x ∧
        ∀ c, IsColimitCocone (h ≫ fullSectionsValue q p P c) ((fullSectionsValue q p P c).app _ x) := by
  have := hq.1
  let inc : (fullSections q p P : SSet.{u}) ⟶ (sections q p : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  obtain ⟨h, x, c, hd, hh, hdg, hcx, hc⟩ := exists_isColimitCocone_sections_of
    IsSplitColimitInFibre (isInitialOver_of_isSplitColimitInFibre hq) (U ≫ inc) fun d hd hb k =>
      exists_isSplitColimitInFibre hq d k (U ≫ fullSectionsValue q p P k) (hU k) (by
        rw [hd]
        ext m y
        rfl) (by rw [hb])
  obtain ⟨hx, -⟩ := id hh
  have hxP : x.1 ∈ P := by
    refine (hP x.1 x.2).2 fun e he => ?_
    have hedge := isCoCartesianEdge_apex (G := {z | IsSplitColimitInFibre z}) hq
      (fun z hz s k y hk hy => (hz s k y hk hy).1)
      (isSplitColimitInFibre_of_isCoCartesianPath hq)
      (SSet.yonedaEquiv.symm e ≫ c) (hc _).2 (hc _).2 fun l => by
      have hl := (hP _ (U.app _ l).2.1).1 ((vertex_mem_fullSubcomplex_iff _).1 (U.app _ l).2.2) e he
      rw [show (U.app _ l).1 = ((U ≫ inc) ≫ (sections q p).ι).app _ l from rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← SSet.yonedaEquiv.apply_symm_apply e,
        ← SSet.yonedaEquiv_comp] at hl
      convert hl using 2
      rw [Category.assoc, relativeDiagrams.diagram_natural, hdg]
      ext m t
      rfl
    rw [← hcx, ← SSet.yonedaEquiv.apply_symm_apply e, ← SSet.yonedaEquiv_comp]
    rwa [apex, Category.assoc] at hedge
  have hrange : Subcomplex.range (h ≫ (sections q p).ι) ≤ fullSections q p P := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun y => ?_)
    · rintro m _ ⟨y, rfl⟩
      exact (h.app m y).2
    obtain ⟨l, t⟩ := y
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : NDelta.{u} 1 ⟶ (sections q p : SSet.{u}) => (φ.app _ l).1 ∈ P)
        hd).mpr ((vertex_mem_fullSubcomplex_iff _).1 (U.app _ l).2.2)
    · exact (congrArg (fun φ : NDelta.{u} 1 ⟶ (sections q p : SSet.{u}) => (φ.app _ l).1 ∈ P)
        hx).mpr ((congrArg (fun z : (sections q p : SSet.{u}) _⦋0⦌ => z.1 ∈ P)
          (SSet.const_app_vertex x l)).mpr hxP)
  let h' : NDelta.{u} 1 ⊗ Δ[1] ⟶ (fullSections q p P : SSet.{u}) := Subcomplex.lift _ hrange
  let x' : (fullSections q p P : SSet.{u}) _⦋0⦌ :=
    ⟨x.1, x.2, (vertex_mem_fullSubcomplex_iff _).2 hxP⟩
  have h₀ : ι₀ ≫ h' = U := by
    ext m l
    exact Subtype.ext (congrArg (fun φ : _ ⟶ (sections q p : SSet.{u}) => (φ.app m l).1) hd)
  have hx' : ι₁ ≫ h' = SSet.const x' := by
    ext m l
    exact Subtype.ext (congrArg (fun φ : _ ⟶ (sections q p : SSet.{u}) => (φ.app m l).1) hx)
  have hcol : ∀ k, IsColimitCocone (h' ≫ fullSectionsValue q p P k) ((fullSectionsValue q p P k).app _ x') := fun k =>
    ((hc k).2 _ _ _ (by
      rw [(hc k).1]
      ext m y
      rfl) (by
      rw [apexAt]
      refine Eq.trans ?_ (congrArg (fun φ : C ⟶ V => φ.app _ k) hcx).symm
      rw [show x.1 = (sections q p).ι.app _ x from rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact congrArg ((MonoidalClosed.uncurry (sections q p).ι).app (op ⦋0⦌))
        (Prod.ext (SSet.const_app_vertex k x) (SSet.const_app_vertex x k).symm))).1
  refine ⟨h', x', h₀, isColimitCocone_fullSections_of_values hq hx' (fun k => ?_) hcol, hcol⟩
  rw [← Category.assoc, h₀]
  exact hU k

end FieldTheoryResults.DefectTriple
