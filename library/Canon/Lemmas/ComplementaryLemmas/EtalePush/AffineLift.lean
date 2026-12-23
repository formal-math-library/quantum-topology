import Canon.Lemmas.ComplementaryLemmas.EtalePush.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Lifts of sections on affine étale covers

Let `F ⟶ G` be a locally surjective map of étale sheaves. A section of `G` over an affine scheme
lifts to `F` on one étale cover by an affine scheme (`exists_affine_lift`): sections over a finite
disjoint union can be given on its members.
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ a b, FunLike (FC a b) (CC a) (CC b)] [ConcreteCategory C FC] {Y : Scheme.{u}}
  [Y.smallEtaleTopology.HasSheafCompose (forget C)] {F G : Sheaf Y.smallEtaleTopology C}

/-- A sheaf with values in a concrete category satisfies the sheaf condition for all covering
sieves. -/
lemma isSheafFor_forget (F : Sheaf Y.smallEtaleTopology C) {W : Y.Etale}
    {R : Sieve W} (hR : R ∈ Y.smallEtaleTopology W) :
    Presieve.IsSheafFor (F.obj ⋙ forget C) R.arrows :=
  (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose Y.smallEtaleTopology (forget C)).obj F).2 _ hR

/-- There is only one section over the empty scheme. -/
lemma eq_of_isEmpty (F : Sheaf Y.smallEtaleTopology C) (Z : Y.Etale)
    (hZ : IsEmpty Z.left) (a b : ToType (F.obj.obj (op Z))) : a = b :=
  (isSheafFor_forget F (W := Z) (R := ⊥) ((mem_smallEtaleTopology_iff _).2 fun x ↦
    (hZ.false x).elim)).isSeparatedFor.ext fun _ _ h ↦ h.elim

/-- A section over a disjoint union lifts along `f` if its restrictions to the members do. -/
lemma exists_app_eq_of_disjoint (f : F ⟶ G) {ι : Type u} {W : Y.Etale} {Z : ι → Y.Etale}
    (w : ∀ i, Z i ⟶ W) [∀ i, Mono (w i).left] (hw : ⋃ i, Set.range (w i).left = .univ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (w i).left) (Set.range (w j).left))
    (s : ToType (G.obj.obj (op W))) (h : ∀ i, ∃ t, f.hom.app (op (Z i)) t = G.obj.map (w i).op s) :
    ∃ t, f.hom.app (op W) t = s := by
  choose t ht using h
  have hcov := (ofArrows_mem_smallEtaleTopology_iff w).2 hw
  obtain ⟨t', ht', -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    ((Presieve.isSheafFor_iff_generate _).2 (isSheafFor_forget F hcov)) t fun i j V gi gj hg ↦ by
      by_cases hij : i = j
      · subst hij
        have : gi = gj := by
          apply MorphismProperty.Over.Hom.ext
          rw [← cancel_mono (w i).left]
          exact congrArg (fun k ↦ k.left) hg
        rw [this]
      · exact eq_of_isEmpty F V ⟨fun v ↦ Set.disjoint_left.1 (hdisj i j hij) ⟨gi.left v, rfl⟩
          ⟨gj.left v, (congrArg (fun k ↦ k.left v) hg).symm⟩⟩ _ _
  refine ⟨t', ((Presieve.isSheafFor_iff_generate _).2 (isSheafFor_forget G hcov)).isSeparatedFor.ext
    fun _ _ ⟨i⟩ ↦ ?_⟩
  refine (NatTrans.naturality_apply f.hom (w i).op t').symm.trans (Eq.trans ?_ (ht i))
  exact congrArg (f.hom.app (op (Z i))) (ht' i)

/-- A section that lifts locally lifts on an affine étale cover of an affine scheme. -/
theorem exists_affine_lift (f : F ⟶ G) [Sheaf.IsLocallySurjective f] (U : Y.Etale)
    [IsAffine U.left]
    (s : ToType (G.obj.obj (op U))) : ∃ (W : Y.Etale) (π : W ⟶ U), IsAffine W.left ∧
      Surjective π.left ∧
      ∃ t, f.hom.app (op W) t = G.obj.map π.op s := by
  have hs := (mem_smallEtaleTopology_iff _).1 (Presheaf.imageSieve_mem Y.smallEtaleTopology f.hom s)
  choose Z g hg z hz using hs
  choose V hV hzV using fun u ↦ exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z u) trivial
  let A (u : U.left) : Y.Etale := Etale.mk ((V u).ι ≫ (Z u).hom)
  let a (u : U.left) : A u ⟶ Z u := MorphismProperty.Over.homMk (V u).ι
  let b (u : U.left) : A u ⟶ U := a u ≫ g u
  have hb (u : U.left) : u ∈ Set.range (b u).left := by
    refine ⟨⟨z u, (hzV u).1⟩, hz u⟩
  have hopen (u : U.left) : IsOpen (Set.range (b u).left) := (b u).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen fun u _ ↦
    Set.mem_iUnion.2 ⟨u, hb u⟩
  let B (i : t) : Scheme.{u} := (A i).left
  have (i : t) : IsAffine (B i) := hV i
  let k (i : t) : B i ⟶ Y := (A i).hom
  have : AlgebraicGeometry.Etale (Sigma.desc k) :=
    IsZariskiLocalAtSource.sigmaDesc fun i ↦ (A i).prop
  let W : Y.Etale := Etale.mk (Sigma.desc k)
  let w (i : t) : A i ⟶ W := MorphismProperty.Over.homMk (Sigma.ι B i) (Sigma.ι_desc k i)
  let π : W ⟶ U := MorphismProperty.Over.homMk (Sigma.desc fun i ↦ (b i).left)
    (Sigma.hom_ext _ _ fun i ↦ (Sigma.ι_desc_assoc (fun i : t ↦ (b i).left) i U.hom).trans
      ((MorphismProperty.Over.w (b i)).trans (Sigma.ι_desc k i).symm))
  have hπ (i : t) : w i ≫ π = b i :=
    MorphismProperty.Over.Hom.ext (Sigma.ι_desc (fun i : t ↦ (b i).left) i)
  have (i : t) : Mono (w i).left := inferInstanceAs (Mono (Sigma.ι B i))
  refine ⟨W, π, inferInstanceAs (IsAffine (∐ B)), ?_, exists_app_eq_of_disjoint f w ?_ ?_ _ ?_⟩
  · refine Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_of_forall fun u ↦ ?_)
    obtain ⟨i, hi, hu⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ u))
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hu⟩
  · exact (sigmaOpenCover B).iUnion_range
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hij (congrArg Sigma.fst ((sigmaι_eq_iff B j i y x).1 hy)).symm
  · intro i
    obtain ⟨t, ht⟩ := (Presheaf.imageSieve f.hom s).downward_closed (hg i) (a i)
    refine ⟨t, ht.trans ((congrArg (fun k ↦ G.obj.map k.op s) (hπ i)).symm.trans ?_)⟩
    exact Functor.map_comp_apply G.obj π.op (w i).op s

end ComplementaryLemmas
