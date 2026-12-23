/-
Restriction of sections along a monomorphism: inner fibration and lifts of invertible edges.
-/
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.LinearConservative
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SectionKan.Sections
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Restriction of sections along a monomorphism

For an inner fibration `q : V ⟶ S` and a monomorphism `i : P ⟶ Q`, restriction along `i` from
sections of `q` over a map on `Q` to sections over its restriction is an inner fibration, and
invertible edges lift along it (Lurie, *Higher topos theory*, 2.4.6.5, in relative form).  Both
statements hold for the full parts cut out by conditions on vertices, the condition upstairs
being invariant under natural equivalence over the base.

## Main results

* `FieldTheoryResults.DefectTriple.innerFibration_restrict`: the inner fibration.
* `FieldTheoryResults.DefectTriple.exists_invertible_lift`: the lifts of invertible edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

open InfinityCat.LocalizationExistence (isInvertibleEdge_app)

variable {P Q V S : SSet.{u}} {q : V ⟶ S} {v : Q ⟶ S} {u₀ : P ⟶ S}
  {A : Set (((ihom Q).obj V) _⦋0⦌)} {B : Set (((ihom P).obj V) _⦋0⦌)}

/-- The value of the map of an edge at an end is that end. -/
theorem endpoint {X : SSet.{u}} (t : X _⦋1⦌) (j : Fin 2) :
    (yonedaEquiv.symm t).app _ (stdSimplex.obj₀Equiv.symm j) = X.δ j.rev t := by
  have h := SSet.yonedaEquiv_comp (stdSimplex.δ j.rev) (yonedaEquiv.symm t)
  rw [yonedaEquiv_symm_δ, Equiv.apply_symm_apply] at h
  refine Eq.trans ?_ h.symm
  refine congrArg ((yonedaEquiv.symm t).app _) (SSet.stdSimplex.ext _ _ fun l => ?_)
  fin_cases j <;> fin_cases l <;> rfl

/-- Restriction along a monomorphism between full parts of the sections of an inner fibration is
an inner fibration. -/
theorem innerFibration_restrict (i : P ⟶ Q) [Mono i] [InnerFibration q] (h : i ≫ v = u₀)
    (hAB : ∀ s ∈ A, (sections q v).obj (op ⦋0⦌) s → ((pre i).app V).app _ s ∈ B) :
    InnerFibration (SectionKan.restrict (q := q) i h hAB) := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, j, h0, hn⟩
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  let pb := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i q
  have := innerFibration_pullbackObjObjπ pb
  let w : Δ[n + 2] ⟶ (ihom Q).obj S := SSet.const (homVertexEquiv Q S v)
  have hw : (τ ≫ (fullSections q u₀ B).ι) ≫ (ihom P).map q = w ≫ (pre i).app S := by
    rw [Category.assoc, ← Subcomplex.homOfLE_ι (inf_le_left : fullSections q u₀ B ≤ sections q u₀),
      Category.assoc, fibre_ι_comp, comp_const, comp_const, const_comp]
    refine congrArg SSet.const ((homVertexEquiv P S).symm.injective ?_)
    rw [homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h]
  let b₀ := pb.isPullback.lift (τ ≫ (fullSections q u₀ B).ι) w hw
  have hres : σ₀ ≫ (fullSections q v A).ι ≫ (pre i).app V =
      Λ[n + 2, j].ι ≫ τ ≫ (fullSections q u₀ B).ι := by
    rw [← SectionKan.restrict_ι (q := q) (P := A) (Q := B) i h hAB, ← Category.assoc, sq.w,
      Category.assoc]
  have hconst : σ₀ ≫ (fullSections q v A).ι ≫ (ihom Q).map q = Λ[n + 2, j].ι ≫ w := by
    rw [← Subcomplex.homOfLE_ι (inf_le_left : fullSections q v A ≤ sections q v), Category.assoc,
      fibre_ι_comp, comp_const, comp_const, comp_const]
  have hsq : CommSq (σ₀ ≫ (fullSections q v A).ι) Λ[n + 2, j].ι pb.π b₀ := ⟨by
    apply pb.isPullback.hom_ext
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pb.π_fst).trans
        ((Category.assoc _ _ _).trans hres))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pb.isPullback.lift_fst _ _ _))).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pb.π_snd).trans
        ((Category.assoc _ _ _).trans hconst))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pb.isPullback.lift_snd _ _ _))).symm⟩
  have hl : InnerFibration pb.π := inferInstance
  obtain ⟨hlift⟩ := hl.mem _ (SSet.horn_ι_mem_innerHornInclusions h0 hn)
  have : hsq.HasLift := hlift hsq
  have hfst : hsq.lift ≫ (pre i).app V = τ ≫ (fullSections q u₀ B).ι :=
    (congrArg (hsq.lift ≫ ·) pb.π_fst).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pb.fst) hsq.fac_right).trans (pb.isPullback.lift_fst _ _ _)))
  have hsnd : hsq.lift ≫ (ihom Q).map q = w :=
    (congrArg (hsq.lift ≫ ·) pb.π_snd).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pb.snd) hsq.fac_right).trans (pb.isPullback.lift_snd _ _ _)))
  have hrange : Subcomplex.range hsq.lift ≤ fullSections q v A := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun y => ?_)
    · exact hsnd
    · have hy : y ∈ (SSet.horn (n + 2) j).obj (op ⦋0⦌) := by rw [SSet.horn_obj_zero]; trivial
      have h1 : hsq.lift.app _ y = (σ₀.app _ ⟨y, hy⟩).1 :=
        congrArg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) hsq.fac_left
      rw [h1]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ₀.app _ ⟨y, hy⟩).2.2
  refine ⟨⟨⟨Subcomplex.lift hsq.lift hrange, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fullSections q v A).ι, Category.assoc, Subcomplex.lift_ι, hsq.fac_left]
  · rw [← cancel_mono (fullSections q u₀ B).ι, Category.assoc, SectionKan.restrict_ι,
      ← Category.assoc, Subcomplex.lift_ι]
    exact hfst

/-- An invertible edge of the restricted sections lifts to an invertible edge of the sections,
from any given source, when the condition upstairs is invariant under natural equivalence over
the base. -/
theorem exists_invertible_lift (i : P ⟶ Q) [Mono i] [InnerFibration q] [Quasicategory S]
    (h : i ≫ v = u₀)
    (hAB : ∀ s ∈ A, (sections q v).obj (op ⦋0⦌) s → ((pre i).app V).app _ s ∈ B)
    (hA : ∀ x y : ((ihom Q).obj V) _⦋0⦌, AreNaturallyEquivalentOver q
      ((homVertexEquiv Q V).symm x) ((homVertexEquiv Q V).symm y) → x ∈ A → y ∈ A)
    (x : (fullSections q v A : SSet.{u}) _⦋0⦌) {y : (fullSections q u₀ B : SSet.{u}) _⦋0⦌}
    (f : Edge ((SectionKan.restrict (q := q) i h hAB).app _ x) y) (hf : IsInvertibleEdge f) :
    ∃ (x' : (fullSections q v A : SSet.{u}) _⦋0⦌) (e : Edge x x'), IsInvertibleEdge e ∧
      (SectionKan.restrict (q := q) i h hAB).app _ e.edge = f.edge := by
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := SectionKan.quasicategory_fullSections q u₀ B
  let a : Q ⟶ V := (homVertexEquiv Q V).symm x.1
  let F : (Δ[1] : SSet.{u}) ⟶ (fullSections q u₀ B : SSet.{u}) := yonedaEquiv.symm f.edge
  let R := Subcomplex.range i
  let e₀ := inv (Subcomplex.toRange i)
  have he₀ : e₀ ≫ i = R.ι := by simp [e₀, R]
  let g : (R : SSet.{u}) ⊗ Δ[1] ⟶ V :=
    e₀ ▷ _ ≫ uncurry (F ≫ (fullSections q u₀ B).ι)
  have hFι : (F ≫ (fullSections q u₀ B).ι) = yonedaEquiv.symm f.edge.1 :=
    (yonedaEquiv_symm_comp _ _).trans rfl
  have hav : a ≫ q = v := by
    rw [← homVertexEquiv_symm_map_app]
    exact (congrArg (homVertexEquiv Q S).symm ((vertex_mem_fibre_iff _ _ _).1 x.2.1)).trans
      (Equiv.symm_apply_apply _ _)
  have hgv : g ≫ q = R.ι ▷ Δ[1] ≫ fst Q Δ[1] ≫ v := by
    simp only [g]
    rw [Category.assoc, ← Subcomplex.homOfLE_ι (inf_le_left : fullSections q u₀ B ≤ sections q u₀),
      ← Category.assoc F, uncurry_sections_comp, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
      ← h, ← Category.assoc e₀, he₀]
  have hg₀ : ι₀ ≫ g = R.ι ≫ a := by
    simp only [g]
    rw [ι₀_comp_assoc, ← he₀, Category.assoc]
    refine congrArg (e₀ ≫ ·) ?_
    have h1 : (homVertexEquiv P V).symm ((yonedaEquiv.symm f.edge.1).app _
        (stdSimplex.obj₀Equiv.symm 0)) = i ≫ a := by
      rw [show i ≫ a = (homVertexEquiv P V).symm (((pre i).app V).app _ x.1) from
        (homVertexEquiv_symm_pre_app i x.1).symm]
      refine congrArg _ ?_
      exact (endpoint f.edge.1 0).trans (congrArg Subtype.val f.src_eq)
    rw [← h1, homVertexEquiv_symm_app_eq_lift_comp_uncurry, hFι]
    rfl
  have hcomp : ∀ k : (R : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)) := fun k => by
    simp only [g]
    rw [lift_whiskerRight_assoc, SSet.const_comp, hFι, component_uncurry]
    obtain ⟨I⟩ := hf.nonempty_invStruct
    exact isCoCartesianEdge_of_isInvertibleEdge inferInstance
      (Edge.mk' ((SSet.evalAt V _).app _ f.edge.1))
      (isInvertibleEdge_app ((fullSections q u₀ B).ι ≫ SSet.evalAt V _) (e := f.edge) ⟨I.ofEq rfl⟩)
  obtain ⟨G, hG, hG₀, hGq, hGc⟩ := exists_coCartesian_homotopy_extension (p := q) R g a
    (fst Q Δ[1] ≫ v) hg₀ hgv (by rw [hav, SSet.ι₀_fst_assoc]) hcomp fun b _ =>
      ⟨V.σ 0 (a.app _ b), δ_comp_σ_succ_apply (0 : Fin 1) _, by
        rw [σ_naturality_apply, component_fst_comp]
        exact congrArg (S.σ 0) (ConcreteCategory.congr_hom (NatTrans.congr_app hav _) b),
        isCoCartesianEdge_σ inferInstance _⟩
  have hinv : IsInvertibleTransformation G := fun k => by
    obtain ⟨J⟩ := (hGc k).invStruct_of_degenerate (s := v.app _ k) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hGq, component_fst_comp])
    exact CoreKan.isInvertibleEdge_of_invStruct J
  have hGq' : G ≫ q = fst Q Δ[1] ≫ a ≫ q := by rw [hGq, hav]
  let s := yonedaEquiv (curry G)
  have hend : ∀ (j : Fin 2), (homVertexEquiv Q V).symm
      ((curry G).app _ (stdSimplex.obj₀Equiv.symm j)) =
        lift (𝟙 Q) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ G := fun j => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_curry]
  have hs0 : ((ihom Q).obj V).δ 1 s = x.1 := by
    apply (homVertexEquiv Q V).symm.injective
    refine Eq.trans ?_ ((hend 0).trans hG₀)
    exact congrArg (homVertexEquiv Q V).symm ((endpoint s 0).symm.trans (by
      rw [Equiv.symm_apply_apply]))
  have hs1 : (homVertexEquiv Q V).symm (((ihom Q).obj V).δ 0 s) = ι₁ ≫ G := by
    refine Eq.trans ?_ (hend 1)
    exact congrArg (homVertexEquiv Q V).symm ((endpoint s 1).symm.trans (by
      rw [Equiv.symm_apply_apply]))
  have hy : ((ihom Q).obj V).δ 0 s ∈ A := hA x.1 _ (by
    rw [hs1]
    exact areNaturallyEquivalentOver_of_transformation G hG₀ rfl hGq' hinv)
    ((vertex_mem_fullSubcomplex_iff _).1 x.2.2)
  have hsec : s ∈ (sections q v).obj (op ⦋1⦌) := by
    refine range_le_fibre ((ihom Q).map q) _ (curry G) ?_ _ ⟨_, rfl⟩
    rw [← curry_natural_right, hGq]
    exact Monadicity.curry_fst_eq_const v
  have hfull : s ∈ (InfinityCat.fullSubcomplex ((ihom Q).obj V) A).obj (op ⦋1⦌) :=
    mem_fullSubcomplex_of_edge (Edge.mk s hs0 rfl) ((vertex_mem_fullSubcomplex_iff _).1 x.2.2) hy
  let s' : (fullSections q v A : SSet.{u}) _⦋1⦌ := ⟨s, hsec, hfull⟩
  have hsInv : IsInvertibleEdge (Edge.mk' (X := (ihom Q).obj V) s) := by
    obtain ⟨J⟩ := isInvertibleEdge_curry_of_components G fun k => by
      obtain ⟨J⟩ := (hinv k).nonempty_invStruct
      exact ⟨J.ofEq rfl⟩
    exact CoreKan.isInvertibleEdge_of_invStruct (J.ofEq rfl)
  obtain ⟨e₁, he₁, hi₁⟩ := exists_invertible_fibre_edge hsInv
    (s := homVertexEquiv Q S v) (by
      obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hsec
      exact hφ.symm.trans (congrArg (fun ψ => ((ihom Q).obj S).map (Quiver.Hom.op ψ) _)
        (Subsingleton.elim (α := (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _)))
  refine ⟨_, Edge.mk s' (Subtype.ext hs0) rfl,
    isInvertibleEdge_of_edge_eq (f := Edge.mk' s') rfl
      (isInvertibleEdge_inf_fullSubcomplex s'
        (isInvertibleEdge_of_edge_eq (f := Edge.mk' e₁) (Subtype.ext he₁) hi₁)), Subtype.ext ?_⟩
  change ((pre i).app V).app _ s = f.edge.1
  refine yonedaEquiv.symm.injective (uncurry_injective ?_)
  rw [← yonedaEquiv_symm_comp, uncurry_pre_app, Equiv.symm_apply_apply, uncurry_curry,
    show i ▷ (Δ[1] : SSet.{u}) = Subcomplex.toRange i ▷ _ ≫ R.ι ▷ _ from
      (congrArg (· ▷ _) (Subcomplex.toRange_ι i).symm).trans (comp_whiskerRight _ _ _),
    Category.assoc, hG]
  simp only [g]
  rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp, hFι]

end FieldTheoryResults.DefectTriple

end
