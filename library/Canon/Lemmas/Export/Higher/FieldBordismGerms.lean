/-
Germs of fields along cores, and the source of a morphism of bordisms with fields.
-/
import Canon.Export.Higher.FieldBordism

/-!
# Germs of fields

A field on a whole family has a germ along every set of points, and two fields have one germ exactly
when they agree near the set.  Germs along a set do not see what is outside an open part containing
it, so a morphism of bordisms and a germ of fields on its target determine the germ of fields on its
source.

## Main results

* `Export.fieldGerm_eq_iff`: when two fields have one germ.
* `Export.FieldGerm.bijective_pullback`: germs restrict to open parts bijectively.
* `Export.existsUnique_source`: the structure on the source of a morphism is pulled back from the
  target.
-/

open CategoryTheory Limits Opposite Set Simplicial TopologicalSpace

noncomputable section

namespace Export

open Manifold Manifold.StructuredSite

variable {S : StructuredSite} {d : ℕ} {k k' : SimplexCategoryᵒᵖ} {X Y : S.FEmb d}
  {D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}}

/-- The inclusion of the part of a family over an open set. -/
abbrev openPartIncl (X : S.FEmb d) (O : Opens X.Tot) : openPart X O ⟶ X :=
  openFamilyIncl X (openEmbedding_openIncl X.total O)

/-- The restriction of a morphism to open parts followed by the inclusion. -/
theorem openPartMap_incl (a : X ⟶ Y) {O : Opens X.Tot} {P : Opens Y.Tot}
    (h : ∀ x ∈ O, S.reduction.map a.total x ∈ P) :
    openPartMap a h ≫ openPartIncl Y P = openPartIncl X O ≫ a := by
  refine FEmb.hom_ext ?_ ?_ <;> simp [openPartMap, openFamilyIncl]

/-- The restriction of a morphism to an open set and its preimage followed by the inclusion. -/
theorem openPartPull_incl (a : X ⟶ Y) (P : Opens Y.Tot) :
    openPartPull a P ≫ openPartIncl Y P = openPartIncl X (openPreimage a P) ≫ a :=
  openPartMap_incl _ _

/-- Restriction to a smaller open set followed by the inclusion is the inclusion. -/
theorem openPartRes_incl {O P : Opens X.Tot} (h : O ≤ P) :
    openPartRes h ≫ openPartIncl X P = openPartIncl X O :=
  (openPartMap_incl _ _).trans (Category.comp_id _)

/-- The germ along a set of points of a simplex of fields on the whole family. -/
def fieldGerm (c : Set X.Tot) (s : (D.obj (op X)).obj k) : FieldGerm D X c k :=
  Quotient.mk (nearFieldSetoid D X c k)
    ⟨⟨⊤, subset_univ c⟩, (D.map (openPartIncl X ⊤).op).app k s⟩

/-- Two fields on a family have one germ exactly when they agree on an open neighbourhood. -/
theorem fieldGerm_eq_iff {c : Set X.Tot} {s t : (D.obj (op X)).obj k} :
    fieldGerm c s = fieldGerm c t ↔ ∃ O : Opens X.Tot, c ⊆ O ∧
      (D.map (openPartIncl X O).op).app k s = (D.map (openPartIncl X O).op).app k t := by
  have key : ∀ (O : Opens X.Tot) (h : O ≤ ⊤) (v : (D.obj (op X)).obj k),
      (D.map (openPartRes h).op).app k ((D.map (openPartIncl X ⊤).op).app k v) =
        (D.map (openPartIncl X O).op).app k v := fun O h v => by
    rw [field_map_map, openPartRes_incl]
  constructor
  · intro h
    obtain ⟨O, hc, i, i', e⟩ := Quotient.exact (s := nearFieldSetoid D X c k) h
    exact ⟨O, hc, (key O i s).symm.trans (e.trans (key O i' t))⟩
  · rintro ⟨O, hc, e⟩
    exact Quotient.sound (s := nearFieldSetoid D X c k)
      ⟨O, hc, le_top, le_top, (key O _ s).trans (e.trans (key O _ t).symm)⟩

/-- The pullback of the germ of a field is the germ of the pullback. -/
theorem pullback_fieldGerm {c : Set X.Tot} {c' : Set Y.Tot} (a : X ⟶ Y)
    (h : ∀ x ∈ c, S.reduction.map a.total x ∈ c') (θ : k ⟶ k') (s : (D.obj (op Y)).obj k) :
    (fieldGerm c' s).pullback a h θ =
      fieldGerm c ((D.map a.op).app k' ((D.obj (op Y)).map θ s)) := by
  refine Quotient.sound (s := nearFieldSetoid D X c k')
    ⟨openPreimage a ⊤, fun _ _ => trivial, le_rfl, le_top, ?_⟩
  refine (congrArg (fun v => (D.map (openPartRes le_rfl).op).app k'
    ((D.map (openPartPull a ⊤).op).app k' v))
      (NatTrans.naturality_apply (D.map (openPartIncl Y ⊤).op) θ s).symm).trans ?_
  refine (congrArg ((D.map (openPartRes le_rfl).op).app k') (field_map_map _ _ _)).trans
    ((field_map_map _ _ _).trans (Eq.trans ?_ ((congrArg ((D.map (openPartRes le_top).op).app k')
      (field_map_map _ _ _)).trans (field_map_map _ _ _)).symm))
  refine congrArg (fun f => (D.map (Quiver.Hom.op f)).app k' ((D.obj (op Y)).map θ s)) ?_
  rw [openPartPull_incl, ← Category.assoc, ← Category.assoc, openPartRes_incl, openPartRes_incl]

/-- The part of a family over the image of an open set under an open embedding maps into the open
embedding, restricted to that open set. -/
theorem exists_openPart_image {K : S.Obj} {j : K ⟶ X.total}
    (hj : IsStructuredOpenEmbedding S.reduction j) (P : Opens (openFamily X hj).Tot)
    {O : Opens X.Tot} (hO : (O : Set X.Tot) ⊆ S.reduction.map j '' P) :
    ∃ e : openPart X O ⟶ openPart (openFamily X hj) P,
      e ≫ openPartIncl (openFamily X hj) P ≫ openFamilyIncl X hj = openPartIncl X O := by
  have hi : IsStructuredOpenEmbedding S.reduction (openIncl K P ≫ j) :=
    openEmbedding_comp (openEmbedding_openIncl K P) hj
  obtain ⟨e, he⟩ := openEmbedding_exists_lift hi (openIncl X.total O) fun w => by
    obtain ⟨p, hp, hp'⟩ := hO ((range_openIncl X.total O).subset ⟨w, rfl⟩)
    obtain ⟨q, rfl⟩ := (range_openIncl K P).superset hp
    exact ⟨q, (map_comp_apply _ _ q).trans hp'⟩
  refine ⟨{ total := e
            base := 𝟙 X.base
            isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_of_openEmbedding ?_
              (openEmbedding_of_comp (he.symm ▸ openEmbedding_openIncl X.total O) hi) },
    FEmb.hom_ext he ?_⟩
  · change e ≫ openIncl K P ≫ j ≫ X.proj = openIncl X.total O ≫ X.proj
    rw [← he, Category.assoc, Category.assoc]
  · simp [openFamilyIncl]

/-- Morphisms into an open part are equal when their composites with the inclusion are. -/
theorem openFamily_hom_ext {K : S.Obj} {j : K ⟶ X.total}
    (hj : IsStructuredOpenEmbedding S.reduction j) {f g : Y ⟶ openFamily X hj}
    (h : f ≫ openFamilyIncl X hj = g ≫ openFamilyIncl X hj) : f = g := by
  have := openEmbedding_mono hj
  refine FEmb.hom_ext ((cancel_mono j).1 (congrArg FEmb.Hom.total h)) ?_
  simpa [openFamilyIncl] using congrArg FEmb.Hom.base h

/-- The image of an open set under an open embedding. -/
def openImage {K : S.Obj} {j : K ⟶ X.total} (hj : IsStructuredOpenEmbedding S.reduction j)
    (P : Opens (openFamily X hj).Tot) : Opens X.Tot :=
  ⟨S.reduction.map j '' P, hj.2.1.isOpenMap _ P.isOpen⟩

/-- Germs along a set of points restrict bijectively to every open part that contains the set. -/
theorem FieldGerm.bijective_pullback {K : S.Obj} {j : K ⟶ X.total}
    (hj : IsStructuredOpenEmbedding S.reduction j) {c : Set X.Tot}
    (hc : c ⊆ range (S.reduction.map j)) :
    Function.Bijective fun s : FieldGerm D X c k =>
      s.pullback (c := S.reduction.map j ⁻¹' c) (openFamilyIncl X hj) (fun _ hx => hx) (𝟙 k) := by
  constructor
  · intro s t h
    induction s using Quotient.ind with | _ s => ?_
    induction t using Quotient.ind with | _ t => ?_
    obtain ⟨P, hP, i, i', e⟩ := Quotient.exact (s := nearFieldSetoid D (openFamily X hj) _ k) h
    obtain ⟨f, hf⟩ := exists_openPart_image hj P (O := openImage hj P) le_rfl
    have key : ∀ (O : Opens X.Tot) (h : P ≤ openPreimage (openFamilyIncl X hj) O)
        (h' : openImage hj P ≤ O) (v : (D.obj (op (openPart X O))).obj k),
        (D.map f.op).app k ((D.map (openPartRes h).op).app k
          ((D.map (openPartPull (openFamilyIncl X hj) O).op).app k ((D.obj _).map (𝟙 k) v))) =
        (D.map (openPartRes h').op).app k v := fun O h h' v => by
      rw [Functor.map_id_apply, field_map_map, field_map_map]
      refine congrArg (fun g => (D.map (Quiver.Hom.op g)).app k v) (openFamily_hom_ext _ ?_)
      rw [Category.assoc, Category.assoc, openPartPull_incl, openPartRes_incl,
        ← Category.assoc (openPartRes h), openPartRes_incl, hf]
    refine Quotient.sound (s := nearFieldSetoid D X c k) ⟨openImage hj P, fun x hx => ?_,
      ?_, ?_, (key _ i _ s.2).symm.trans ((congrArg ((D.map f.op).app k) e).trans (key _ i' _ t.2))⟩
    · obtain ⟨q, rfl⟩ := hc hx
      exact ⟨q, hP hx, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact i hq
    · rintro _ ⟨q, hq, rfl⟩
      exact i' hq
  · intro u
    induction u using Quotient.ind with | _ u => ?_
    obtain ⟨f, hf⟩ := exists_openPart_image hj u.1.1 (O := openImage hj u.1.1) le_rfl
    have h : u.1.1 ≤ openPreimage (openFamilyIncl X hj) (openImage hj u.1.1) :=
      fun q hq => ⟨q, hq, rfl⟩
    refine ⟨Quotient.mk (nearFieldSetoid D X c k)
      ⟨⟨openImage hj u.1.1, fun x hx => ?_⟩, (D.map f.op).app k u.2⟩,
      Quotient.sound (s := nearFieldSetoid D (openFamily X hj) _ k)
        ⟨u.1.1, u.1.2, h, le_rfl, ?_⟩⟩
    · obtain ⟨q, rfl⟩ := hc hx
      exact ⟨q, u.1.2 hx, rfl⟩
    · refine (congrArg (fun v => (D.map (openPartRes h).op).app k ((D.map (openPartPull
        (openFamilyIncl X hj) (openImage hj u.1.1)).op).app k v))
          (Functor.map_id_apply _ _ _)).trans ?_
      refine (congrArg ((D.map (openPartRes h).op).app k) (field_map_map _ _ _)).trans
        ((field_map_map _ _ _).trans ?_)
      refine congrArg (fun g => (D.map (Quiver.Hom.op g)).app k u.2) (openFamily_hom_ext _
        (openFamily_hom_ext _ ?_))
      rw [openPartRes_incl, Category.assoc, Category.assoc, Category.assoc, hf, openPartPull_incl,
        ← Category.assoc, openPartRes_incl]

variable {U : S.StCart} {l : ℕ} {m : Multisimplex d} {A B : Bordism S U l m}

/-- A germ of a cut-respecting diffeomorphism and a germ of fields on its target determine the germ
of fields on its source that corresponds to it. -/
theorem existsUnique_source (φ : A ⟶ B) (t : FieldGerm D B.family B.core k) :
    ∃! s : FieldGerm D A.family A.core k,
      ∃ σ, Bordism.Germ.mk σ = φ ∧ FieldsCorrespond D σ s t := by
  induction φ using Quotient.ind with | _ σ => ?_
  obtain ⟨s, hs⟩ := (FieldGerm.bijective_pullback (X := A.family) (D := D) (k := k)
    σ.openEmbedding_left σ.core_left).2
      (t.pullback (spanRight σ) (fun x hx => (σ.mem_core_iff x).1 hx) (𝟙 k))
  refine ⟨s, ⟨σ, rfl, hs⟩, ?_⟩
  rintro s' ⟨σ', hσ, hs'⟩
  obtain ⟨K, h, h', ho, hl, hr, hc⟩ := Quotient.exact (s := Bordism.spanSetoid A B) hσ.symm
  have hj : IsStructuredOpenEmbedding S.reduction (h ≫ σ.left) :=
    openEmbedding_comp ho σ.openEmbedding_left
  let a : openFamily A.family hj ⟶ A.family := openFamilyIncl A.family hj
  let b : openFamily A.family hj ⟶ B.family :=
    { total := h ≫ σ.right
      base := 𝟙 U.obj
      isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_of_openEmbedding
        ((Category.assoc _ _ _).trans ((congrArg (h ≫ ·) σ.over_base.symm).trans
          (Category.assoc _ _ _).symm))
        (openEmbedding_comp ho σ.openEmbedding_right) }
  have hb : ∀ x ∈ S.reduction.map (h ≫ σ.left) ⁻¹' A.core, S.reduction.map b.total x ∈ B.core :=
    fun x hx => by
      rw [mem_preimage, map_comp_apply] at hx
      rw [map_comp_apply]
      exact (σ.mem_core_iff _).1 hx
  refine (FieldGerm.bijective_pullback (X := A.family) hj hc).1 ?_
  exact (FieldsCorrespond.pullback_eq hs' a b h' hl hr rfl (fun _ hx => hx) hb (𝟙 k)).trans
    (FieldsCorrespond.pullback_eq hs a b h rfl rfl rfl (fun _ hx => hx) hb (𝟙 k)).symm

end Export

end
