/-
Tensor-presentable categories move colimit cocones of families varying in one member.
-/
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ProductShapes
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.FoldTransport
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.ProductColimits
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Colimits of families varying in one member

A ⊗-presentable symmetric monoidal infinity-category is presentably symmetric monoidal: the
tensor product is symmetric, so preserving small colimits in one variable is preserving them in
both.  So a cocone of families on a small weakly contractible shape whose members are colimit
cocones, all but one on diagrams equivalent to constant ones, is a colimit cocone and stays one
under every transport (Lurie, *Higher algebra*, 3.2.3.1).

## Main results

* `FieldTheoryResults.DefectTriple.isPresentablySymmetricMonoidal_of_isTensorPresentable`
* `FieldTheoryResults.DefectTriple.isColimitCocone_of_slots`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- **A ⊗-presentable category is presentably symmetric monoidal.** -/
theorem isPresentablySymmetricMonoidal_of_isTensorPresentable {κ : Cardinal.{w}}
    (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C) :
    C.IsPresentablySymmetricMonoidal.{w} := by
  obtain ⟨hκ, -, ⟨hcol, hloc, S, hS, hSc, hgen⟩, hG'⟩ := hC
  have hq := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre C.proj (NFin.pt m)
  let U : SSet.{u} := underlying C.proj
  have : Quasicategory U := quasicategory_fibre C.proj _
  have hU : InfinityCat.IsPresentable.{w} U := ⟨hcol, hloc, κ, S, hκ, hS, hSc, hgen⟩
  refine ⟨⟨inferInstance, hU⟩, ?_⟩
  rintro T ⟨F, G, hF, hG, hFG⟩
  obtain ⟨-, -, E', -, hE'⟩ := hq.isEquivalence_lift_rho_two hG
  let L : ∀ a : U ⟶ U ⊗ U, U ⟶ fibre C.proj (NFin.pt 2) := fun a => a ≫ E'
  have hLG : ∀ a, AreNaturallyEquivalent (L a ≫ lift (G 0) (G 1)) a := fun a => by
    simpa only [L, Category.assoc, Category.comp_id] using hE'.comp_left a
  have hLT : ∀ a, AreNaturallyEquivalent (L a ≫ F) (a ≫ T) := fun a => by
    refine (hFG.comp_left (L a)).trans ?_
    simpa only [Category.assoc] using (hLG a).comp_right T
  have h₀ : ∀ a, AreNaturallyEquivalent (L a ≫ G 0) (a ≫ fst U U) := fun a => by
    have h := (hLG a).comp_right (fst U U)
    exact (congrArg (AreNaturallyEquivalent · _)
      ((Category.assoc _ _ _).trans (congrArg (L a ≫ ·) (lift_fst _ _)))).mp h
  have h₁ : ∀ a, AreNaturallyEquivalent (L a ≫ G 1) (a ≫ snd U U) := fun a => by
    have h := (hLG a).comp_right (snd U U)
    exact (congrArg (AreNaturallyEquivalent · _)
      ((Category.assoc _ _ _).trans (congrArg (L a ≫ ·) (lift_snd _ _)))).mp h
  have hK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K U :=
    fun K h => hU.hasColimitsOfShape h
  -- the functors with a fixed first variable
  have key : ∀ x : U _⦋0⦌,
      SSet.PreservesSmallColimits.{w} (L (lift (SSet.const x) (𝟙 U)) ≫ F) := fun x => by
    refine hG' x _ ⟨G, F, L (lift (SSet.const x) (𝟙 U)), hG, hF, rfl, ?_, fun j => ?_⟩
    · exact (congrArg (AreNaturallyEquivalent _) (lift_snd _ _)).mp (h₁ _)
    · obtain rfl : j = ⟨0, by decide⟩ := Subtype.ext (by
        obtain ⟨j, hj⟩ := j; revert hj; revert j; decide)
      exact (congrArg (AreNaturallyEquivalent _) (lift_fst _ _)).mp (h₀ _)
  refine ⟨fun y => ?_, fun x =>
    preservesSmallColimits_of_areNaturallyEquivalent hK (key x) (hLT _)⟩
  refine preservesSmallColimits_of_areNaturallyEquivalent hK (key y) ?_
  refine (hq.areNaturallyEquivalent_fold_comm hF (hG 0) (hG 1) ?_ ?_).trans (hLT _)
  · refine ((congrArg (AreNaturallyEquivalent _) (lift_fst _ _)).mp (h₀ _)).trans ?_
    exact ((congrArg (AreNaturallyEquivalent _) (lift_snd (𝟙 U) (SSet.const y))).mp (h₁ _)).symm
  · refine ((congrArg (AreNaturallyEquivalent _) (lift_snd _ _)).mp (h₁ _)).trans ?_
    exact ((congrArg (AreNaturallyEquivalent _) (lift_fst (𝟙 U) (SSet.const y))).mp (h₀ _)).symm

/-- A weakly contractible simplicial set has a vertex. -/
theorem nonempty_vertex_of_isWeakEquivalence_toPt {K : SSet.{u}}
    (hK : Canon.IsWeakEquivalence (toPt_o K)) : Nonempty (K _⦋0⦌) := by
  by_contra hne
  obtain ⟨k, -⟩ := (((HigherCat.Bridge.isWeakEquivalence_iff _).1 hK)
    (HigherCat.discrete.obj PEmpty)).2 (HigherCat.HomotopyClass.mk
      (HigherCat.discreteHomEquiv.symm fun c => (hne ⟨(π₀.mk_surjective c).choose⟩).elim))
  obtain ⟨k⟩ := k
  exact PEmpty.elim (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

/-- A cocone of families varying in one member is moved to colimit cocones by all transports. -/
theorem preservesColimitOf_of_varying_member (hC : C.IsPresentablySymmetricMonoidal.{w}) {K : SSet.{u}}
    (hKs : ∀ n, Small.{w} (K.obj n)) (hK : Canon.IsWeakEquivalence (toPt_o K)) {m : ℕ}
    {G : Fin m → ((fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))}
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho m i) (G i))
    (d : K ⟶ (fibre C.proj (NFin.pt m) : SSet.{u}))
    (hd : ∀ i j, i ≠ j → (∃ y, AreNaturallyEquivalent (d ≫ G i) (SSet.const y)) ∨
      ∃ y, AreNaturallyEquivalent (d ≫ G j) (SSet.const y))
    {t : NFin.{u} _⦋0⦌} (f : Edge (NFin.pt m) t)
    {F : (fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ fibre C.proj t}
    (hF : IsAssociatedFunctor C.proj f F) : PreservesColimitOf F d := by
  classical
  have hq := C.isSymmetricMonoidal
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := fun v => quasicategory_fibre C.proj v
  obtain ⟨v⟩ := nonempty_vertex_of_isWeakEquivalence_toPt hK
  by_cases h : ∃ i₀, ∀ y, ¬ AreNaturallyEquivalent (d ≫ G i₀) (SSet.const y)
  · obtain ⟨i₀, hi₀⟩ := h
    have hne : ∀ i, i ≠ i₀ → ∃ y, AreNaturallyEquivalent (d ≫ G i) (SSet.const y) := fun i hi =>
      (hd i i₀ hi).resolve_right fun ⟨y, hy⟩ => hi₀ y hy
    choose y hy using hne
    let L : Fin m → SSet.{u} := fun i => if i = i₀ then K else Δ[0]
    have hL₀ : L i₀ = K := if_pos rfl
    have hL₁ : ∀ i, i ≠ i₀ → L i = Δ[0] := fun i hi => if_neg hi
    let π : ∀ i, K ⟶ L i := fun i => if hi : i = i₀ then eqToHom (hi ▸ hL₀).symm else
      toPt_o K ≫ eqToHom (hL₁ i hi).symm
    let a : ∀ i, L i ⟶ (underlying C.proj : SSet.{u}) := fun i =>
      if hi : i = i₀ then eqToHom (hi ▸ hL₀) ≫ d ≫ G i₀ else SSet.const (y i hi)
    have hπ₀ : π i₀ = eqToHom hL₀.symm := dif_pos rfl
    refine
      SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.preservesColimitOf_product
      hC (L := L) (fun i n => ?_)
      (fun i => ?_) (fun i => ?_) π (fun n => ⟨fun x x' hx => ?_, fun z => ?_⟩) a hG
      (fun i => ?_) f hF
    · by_cases hi : i = i₀
      · subst hi; rw [hL₀]; exact hKs n
      · rw [hL₁ i hi]; infer_instance
    · by_cases hi : i = i₀
      · subst hi; rw [hL₀]; exact ⟨v⟩
      · rw [hL₁ i hi]; exact ⟨stdSimplex.obj₀Equiv.symm 0⟩
    · by_cases hi : i = i₀
      · subst hi; rw [hL₀]; exact hK
      · rw [hL₁ i hi]
        have : IsIso (toPt_o (Δ[0] : SSet.{u})) :=
          ⟨𝟙 _, stdSimplex.isTerminalObj₀.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
        exact (HigherCat.Bridge.isWeakEquivalence_iff _).2
          (HigherCat.isWeakEquivalence_of_isIso _)
    · have hx₀ := congrFun hx i₀
      have : IsIso (π i₀) := by rw [hπ₀]; infer_instance
      exact ((isIso_iff_bijective ((π i₀).app n)).1 inferInstance).1 hx₀
    · have : IsIso (π i₀) := by rw [hπ₀]; infer_instance
      obtain ⟨x, hx⟩ := ((isIso_iff_bijective ((π i₀).app n)).1 inferInstance).2 (z i₀)
      refine ⟨x, funext fun i => ?_⟩
      by_cases hi : i = i₀
      · subst hi; exact hx
      · have : Subsingleton ((L i).obj n) := by
          rw [hL₁ i hi]
          exact ⟨fun a b => SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _⟩
        exact Subsingleton.elim _ _
    · by_cases hi : i = i₀
      · subst hi
        simp only [π, a, dite_true, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact .refl _
      · simp only [π, a, dif_neg hi, Category.assoc, comp_const]
        exact (hy i hi).areEquivalentMaps
  · push Not at h
    choose y hy using h
    have hd' : AreNaturallyEquivalent d (SSet.const (d.app _ v)) := by
      refine hq.areNaturallyEquivalent_of_rho hG fun i => ?_
      rw [SSet.const_comp]
      have e := (hy i).comp_left (SSet.const (X := K) v)
      rw [SSet.comp_const, SSet.const_comp] at e
      exact (hy i).trans e.symm
    refine PreservesColimitOf.congr_diagram ?_ hd'.symm.areEquivalentMaps
    exact PreservesColimitOf.of_isColimitCylinder (k := SSet.const (d.app _ v))
      (SSet.comp_const _ _) (isColimitCylinder_const_of_contractible hK _)
      (by rw [SSet.const_comp]; exact isColimitCylinder_const_of_contractible hK _)

/-- **Cocones of families varying in one member.**  If all members are colimit cocones and of
any two the diagram of one is equivalent to a constant one, the cocone is a colimit cocone and
so are all its transports. -/
theorem isColimitCocone_of_slots (hC : C.IsPresentablySymmetricMonoidal.{w}) {K : SSet.{u}}
    (hKs : ∀ n, Small.{w} (K.obj n)) (hK : Canon.IsWeakEquivalence (toPt_o K)) {m : ℕ}
    {G : Fin m → ((fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))}
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho m i) (G i))
    {k : K ⊗ Δ[1] ⟶ (fibre C.proj (NFin.pt m) : SSet.{u})}
    {x : (fibre C.proj (NFin.pt m) : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ k = SSet.const x)
    (hcol : ∀ i, IsColimitCocone (k ≫ G i) ((G i).app _ x))
    (hd : ∀ i j, i ≠ j → (∃ y, AreNaturallyEquivalent (ι₀ ≫ k ≫ G i) (SSet.const y)) ∨
      ∃ y, AreNaturallyEquivalent (ι₀ ≫ k ≫ G j) (SSet.const y)) :
    IsColimitCocone k x ∧ ∀ {t : NFin.{u} _⦋0⦌} (f : Edge (NFin.pt m) t)
      (F : (fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ fibre C.proj t),
      IsAssociatedFunctor C.proj f F → IsColimitCocone (k ≫ F) (F.app _ x) := by
  have hq := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := fun v => quasicategory_fibre C.proj v
  obtain ⟨G', hG', hGe⟩ := hq.segal m
  have hk : IsColimitCocone k x := by
    refine (hGe.isColimitCocone_comp_iff hx).1 (isColimitCocone_pi fun i => ?_)
    have e : AreNaturallyEquivalent (G i) (G' i) :=
      (hG i).areNaturallyEquivalent hc rfl (hG' i)
    simp only [Category.assoc, Pi.lift_π]
    convert (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hx).1 (hcol i) using 1
    exact congrArg (fun φ => φ.app (op ⦋0⦌) x) (Pi.lift_π G' i)
  refine ⟨hk, fun {t} f F hF => isColimitCocone_iff_isColimitCylinder.2 ?_⟩
  exact preservesColimitOf_of_varying_member hC hKs hK hG (ι₀ ≫ k)
    (fun i j hij => by simpa only [Category.assoc] using hd i j hij) f hF k x rfl
    (isColimitCocone_iff_isColimitCylinder.1 hk)

end FieldTheoryResults.DefectTriple

end
