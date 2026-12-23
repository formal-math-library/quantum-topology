/-
Final vertices in quasicategories with an initial vertex and colimits of shapes with one.
-/
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.PresentableLimits.FinalVertex
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.InfinityCat.Representability.SquareExtension
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint

/-!
# Final vertices in quasicategories with an initial vertex

Let `E` be a quasicategory with small fillers and a strongly initial vertex `e`, which has the
colimits of the small diagrams whose shape has a strongly initial vertex.  Small models that
contain `e` are such shapes, so they have colimits, and so is the span, so `E` has pushouts and
with them colimits of boundaries.  If every vertex is weakly a colimit of a diagram with values,
up to invertible edges, in a small set of vertices, the colimit of the small model on that set
and `e` is weakly final, and so `E` has a strongly final vertex.

## Main results

* `FieldTheoryResults.DefectTriple.exists_smallModel_isStronglyInitial`: small models that keep an initial
  vertex.
* `FieldTheoryResults.DefectTriple.hasColimitsOfShape_boundary`: colimits of boundaries.
* `FieldTheoryResults.DefectTriple.exists_isStronglyFinal_of_isStronglyInitial`: the final vertex.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FieldTheoryResults.DefectTriple

variable {E : SSet.{u}} [Quasicategory E]

/-- A small set of vertices and a strongly initial vertex lie in a small model in which that
vertex stays strongly initial. -/
theorem exists_smallModel_isStronglyInitial (hfill : HasSmallFillers.{w} E) {e : E _⦋0⦌}
    (he : IsStronglyInitial e) (S : Set (E _⦋0⦌)) [Small.{w} S] :
    ∃ J : E.Subcomplex, (∀ d, Small.{w} (J.obj d)) ∧ e ∈ J.obj (op ⦋0⦌) ∧
      (∀ x ∈ S, x ∈ J.obj (op ⦋0⦌)) ∧
      (∀ (B : SSet.{u}) (A : B.Subcomplex), (∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) →
        ∀ f : B ⟶ E, Subcomplex.range (A.ι ≫ f) ≤ J →
          ∃ g : B ⟶ E, Subcomplex.range g ≤ J ∧ RelHomotopic A f g) ∧
      ∃ k : (J : SSet.{u}) _⦋0⦌, IsStronglyInitial k := by
  have : Small.{w} ({e} : Set (E _⦋0⦌)) := Countable.toSmall _
  obtain ⟨J, hJ, hJ₀, hmodel⟩ := hfill.exists_smallModel_of_vertices ({e} ∪ S)
  refine ⟨J, hJ, (hJ₀ e).2 (Or.inl rfl), fun x hx => (hJ₀ x).2 (Or.inr hx), hmodel,
    ⟨⟨e, (hJ₀ e).2 (Or.inl rfl)⟩, fun n σ hσ => ?_⟩⟩
  obtain ⟨τ, hτ⟩ := he n (σ ≫ J.ι) (congrArg Subtype.val hσ)
  obtain ⟨g, hgJ, hτg⟩ := hmodel Δ[n + 1] ∂Δ[n + 1]
    (fun b => by simp [boundary_obj_eq_univ]) τ (by
      rw [hτ]
      rintro d _ ⟨b, rfl⟩
      exact (σ.app d b).2)
  refine ⟨Subcomplex.lift g hgJ, ?_⟩
  rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, hτg.comp_eq, hτ]

/-- The span in the square has a strongly initial vertex, its corner. -/
theorem exists_isStronglyInitial_squareSpan :
    ∃ k : (squareSpan.{u} : SSet.{u}) _⦋0⦌, IsStronglyInitial k := by
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hz : IsStronglyInitial z := by
    rw [← isStronglyInitial_app_iff_of_isIso (stdSimplex.isoNerve.{u} 1).hom]
    exact fun n σ hσ => nerve_boundary_extension_of_isInitial (X := ULift.up.{u} (0 : Fin 2))
      (Limits.IsInitial.ofUniqueHom (fun n ↦ homOfLE (Fin.zero_le n.down))
        (fun _ _ ↦ Subsingleton.elim _ _)) n σ hσ
  refine ⟨⟨(z, z), Or.inl fun _ => rfl⟩, fun n σ hσ => ?_⟩
  obtain ⟨a, ha⟩ := hz n (σ ≫ squareSpan.ι ≫ fst _ _) (congrArg (fun q => q.1.1) hσ)
  obtain ⟨b, hb⟩ := hz n (σ ≫ squareSpan.ι ≫ snd _ _) (congrArg (fun q => q.1.2) hσ)
  have hab : ∂Δ[n + 1].ι ≫ lift a b = σ ≫ squareSpan.ι := by
    rw [comp_lift, ha, hb, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
  -- a chain in the square lies in the span when its last vertex does
  refine ⟨Subcomplex.lift (lift a b) ?_,
    by rw [← cancel_mono squareSpan.ι, Category.assoc, Subcomplex.lift_ι, hab]⟩
  rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
  let top : (Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
    (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op x
  have htop : (lift a b).app _ top ∈ squareSpan.obj (op ⦋0⦌) := by
    refine Set.mem_of_eq_of_mem ?_ (σ.app _ ⟨top, by simp [boundary_obj_eq_univ]⟩).2
    exact congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] =>
      φ.app _ ⟨top, by simp [boundary_obj_eq_univ]⟩) hab
  rw [NatTrans.naturality_apply] at htop
  rcases htop with h | h
  · exact Or.inl fun l => le_antisymm
      (((stdSimplex.asOrderHom _).monotone (Fin.le_last l)).trans_eq (h 0)) (Fin.zero_le _)
  · exact Or.inr fun l => le_antisymm
      (((stdSimplex.asOrderHom _).monotone (Fin.le_last l)).trans_eq (h 0)) (Fin.zero_le _)

/-- A quasicategory with an initial vertex and the colimits of small diagrams whose shape has one
has colimits of boundaries. -/
theorem hasColimitsOfShape_boundary {e : E _⦋0⦌} (he : IsStronglyInitial e)
    (hcolim : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → ∀ k : K _⦋0⦌, IsStronglyInitial k →
      HasColimitsOfShape K E)
    (n : ℕ) : HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) E := by
  obtain ⟨k, hk⟩ := exists_isStronglyInitial_squareSpan.{u}
  exact (hasColimitsOfShape_and_preserves_of_finite (F := 𝟙 E) he he
    (hasColimitsOfShape_of_iso_shape squareSpanIsoPushout
      (hcolim _ (fun _ => Countable.toSmall _) k hk))
    (fun h y hh => by simpa using hh) _).1

/-- A colimit of a small model on a vertex that receives an edge from every vertex is strongly
final, if boundaries have colimits. -/
theorem isStronglyFinal_of_smallModel
    (hE : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) E) (J : E.Subcomplex)
    (hmodel : ∀ (B : SSet.{u}) (A : B.Subcomplex), (∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) →
      ∀ f : B ⟶ E, Subcomplex.range (A.ι ≫ f) ≤ J →
        ∃ g : B ⟶ E, Subcomplex.range g ≤ J ∧ RelHomotopic A f g)
    {w : E _⦋0⦌} (hwJ : w ∈ J.obj (op ⦋0⦌)) (hw : ∀ x : E _⦋0⦌, Nonempty (Edge x w))
    {P : (J : SSet.{u}) ⊗ Δ[1] ⟶ E} {u : E _⦋0⦌} (hP : IsColimitCocone P u)
    (hP₀ : ι₀ ≫ P = J.ι) : IsStronglyFinal u := by
  let k₀ : (J : SSet.{u}) _⦋0⦌ := ⟨w, hwJ⟩
  refine isStronglyFinal_of_weaklyFinal (k₀ := k₀) hE hw hP hP₀ hP.choose rfl fun q hq₀ hq₁ => ?_
  -- deform relative to the two ends
  let A := sideAndEnds (⊥ : (J : SSet.{u}).Subcomplex)
  obtain ⟨g, hgJ, H, H₀, H₁, HA⟩ := hmodel _ A
    (fun z => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) q
    (by
      rintro d _ ⟨⟨⟨b, t⟩, hbt⟩, rfl⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hbt with ht | hb
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hq₀ d) b) b.2
        · exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hq₁ d) b)
            (J.map _ hwJ)
      · exact hb.elim)
  have hg : A.ι ≫ g = A.ι ≫ q := RelHomotopic.comp_eq ⟨H, H₀, H₁, HA⟩
  refine ⟨Subcomplex.lift g hgJ, H, ?_, ?_, H₀, by rw [Subcomplex.lift_ι, H₁], ?_, ?_⟩
  · rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      ← toEnd_zero_ι (⊥ : (J : SSet.{u}).Subcomplex), Category.assoc, hg, toEnd_zero_ι_assoc, hq₀]
  · rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, const_comp,
      ← toEnd_one_ι (⊥ : (J : SSet.{u}).Subcomplex), Category.assoc, hg, toEnd_one_ι_assoc, hq₁]
    rfl
  · rw [← toEnd_zero_ι (⊥ : (J : SSet.{u}).Subcomplex), comp_whiskerRight, Category.assoc, HA,
      whiskerRight_fst_assoc, toEnd_zero_ι_assoc, hq₀]
  · rw [← toEnd_one_ι (⊥ : (J : SSet.{u}).Subcomplex), comp_whiskerRight, Category.assoc, HA,
      whiskerRight_fst_assoc, toEnd_one_ι_assoc, hq₁]

/-- A quasicategory with small fillers, a strongly initial vertex and the colimits of small
diagrams whose shape has one has a strongly final vertex, if every vertex receives its edges from
a diagram whose values are, up to invertible edges, in a given small set of vertices. -/
theorem exists_isStronglyFinal_of_isStronglyInitial (hfill : HasSmallFillers.{w} E)
    {e : E _⦋0⦌} (he : IsStronglyInitial e)
    (hcolim : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → ∀ k : K _⦋0⦌, IsStronglyInitial k →
      HasColimitsOfShape K E)
    (S : Set (E _⦋0⦌)) [Small.{w} S]
    (hS : ∀ y : E _⦋0⦌, ∃ (K : SSet.{u}) (q : K ⟶ E),
      (∀ k, ∃ r ∈ S, ∃ ε : Edge (q.app _ k) r, Nonempty ε.InvStruct) ∧
      ∀ (u : E _⦋0⦌) (c : K ⊗ Δ[1] ⟶ E), ι₀ ≫ c = q → ι₁ ≫ c = SSet.const u →
        Nonempty (Edge y u)) :
    ∃ z : E _⦋0⦌, IsStronglyFinal z := by
  obtain ⟨J, hJ, -, hJS, hmodel, k₀, hk₀⟩ := exists_smallModel_isStronglyInitial hfill he S
  obtain ⟨P, u, hP₀, hP⟩ := hcolim (J : SSet.{u}) hJ k₀ hk₀ J.ι
  have hu : ∀ y : E _⦋0⦌, Nonempty (Edge y u) := fun y => by
    obtain ⟨K, q, hr, hy⟩ := hS y
    choose r hrS ε hε using hr
    obtain ⟨G, hG⟩ := exists_constantSimplices_family (B := Δ[1])
      fun k => SSet.yonedaEquiv.symm (ε k).edge
    have hend : ∀ k (i : Fin 2), (SSet.yonedaEquiv.symm (ε k).edge).app _
        (stdSimplex.obj₀Equiv.symm i) = ![q.app _ k, r k] i := fun k i => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact (δ_yonedaEquiv_eq_app _ 1).symm.trans
          ((congrArg (E.δ 1) (Equiv.apply_symm_apply _ _)).trans (ε k).src_eq)
      · exact (δ_yonedaEquiv_eq_app _ 0).symm.trans
          ((congrArg (E.δ 0) (Equiv.apply_symm_apply _ _)).trans (ε k).tgt_eq)
    obtain ⟨φ, hφA, hφ₀⟩ := exists_cylinder_extension_zero (constantSimplices K)
      mem_constantSimplices G q (by
        ext m ⟨_, k, rfl⟩
        refine (hG m k _).trans ?_
        exact (NatTrans.naturality_apply _ _ _).trans
          ((congrArg (E.map _) (hend k 0)).trans (NatTrans.naturality_apply q _ k).symm))
      fun n b _ _ => by
        obtain ⟨I⟩ := hε (K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b)
        refine ⟨I.ofEq ?_⟩
        refine (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm.trans (congrArg SSet.yonedaEquiv ?_)
        ext m t
        exact (hG m _ t).symm
    have hφ₁ : ∀ k, (ι₁ ≫ φ).app _ k ∈ J.obj (op ⦋0⦌) := fun k => by
      refine Set.mem_of_eq_of_mem ?_ (hJS _ (hrS k))
      refine Eq.trans ?_ (hend k 1)
      refine Eq.trans ?_ (hG _ k _)
      refine (congrArg (fun ψ : (constantSimplices K : SSet.{u}) ⊗ Δ[1] ⟶ E => ψ.app _
        (⟨k, mem_constantSimplices k⟩, stdSimplex.obj₀Equiv.symm 1)) hφA).trans ?_
      refine congrArg (fun z => G.app (op ⦋0⦌) (z, stdSimplex.obj₀Equiv.symm 1))
        (Subtype.ext ?_)
      change k = K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op k
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
    obtain ⟨g, hgJ, H, H₀, H₁, -⟩ := hmodel K (constantSimplices K) mem_constantSimplices
      (ι₁ ≫ φ) (range_constantSimplices_le _ _ hφ₁)
    obtain ⟨c, hc₀, hc₁, -⟩ := MapEdge.exists_cls_eq (MapEdge.cls φ hφ₀ rfl ≫
      MapEdge.cls H H₀ H₁ ≫
        MapEdge.cls ((Subcomplex.lift g hgJ ▷ Δ[1]) ≫ P)
          (by rw [ι₀_comp_assoc, hP₀, Subcomplex.lift_ι])
          (by rw [ι₁_comp_assoc, hP.choose, comp_const]))
    exact hy u c hc₀ hc₁
  have : Small.{w} ({u} : Set (E _⦋0⦌)) := Countable.toSmall _
  obtain ⟨J', hJ', -, huJ, hmodel', k', hk'⟩ :=
    exists_smallModel_isStronglyInitial hfill he {u}
  obtain ⟨P', z, hP'₀, hP'⟩ := hcolim (J' : SSet.{u}) hJ' k' hk' J'.ι
  exact ⟨z, isStronglyFinal_of_smallModel (hasColimitsOfShape_boundary he hcolim) J' hmodel'
    (huJ u rfl) hu hP' hP'₀⟩

end FieldTheoryResults.DefectTriple
