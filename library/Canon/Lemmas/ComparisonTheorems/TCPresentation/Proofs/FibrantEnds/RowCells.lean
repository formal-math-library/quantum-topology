import Canon.Lemmas.ComparisonTheorems.TCPresentation.ChainRows.Ends
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.ChainCells
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement

/-!
# Cells of algebras in the direction of the rows

In the direction of the rows of a bicategory, cells of algebras extend from horns to simplices with
given source and target.

## Main results

* `ComparisonTheorems.TCPresentation.hasCellLiftsAt_row`
-/

universe w v u

open CategoryTheory Simplicial MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat HigherCat.Bridge Supplements.AlgFamilies
open Canon (MultiSimplex MultiSimplicialSpace)

namespace ComparisonTheorems.TCPresentation

/-- The endomorphisms in the directions of the rows do not change the shapes. -/
theorem isIso_levelDomainMap_toEnd {n m : ℕ} {K : MultiSimplex (n + 1 + m)} (i : Fin m)
    (ε : Fin 2) : IsIso (levelDomainMap.{u} (1 : ℕ) (toEnd K (Fin.natAdd (n + 1) i) ε)) := by
  have h : (takeFunctor (n + 1) m).map (toEnd K (Fin.natAdd (n + 1) i) ε) = 𝟙 _ :=
    funext fun j => toEnd_of_ne (fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega) ε
  have h₁ : IsIso ((takeFunctor (n + 1) m).map (toEnd K (Fin.natAdd (n + 1) i) ε)) := by
    rw [h]
    infer_instance
  have h₂ : IsIso (SSet.stdSimplex.{u}.map ((takeFunctor (n + 1) m).map
      (toEnd K (Fin.natAdd (n + 1) i) ε) (Fin.last n))) :=
    @Functor.map_isIso _ _ _ _ _ _ SSet.stdSimplex.{u} _ ((isIso_pi_iff _).1 h₁ (Fin.last n))
  exact (whiskerLeftIso _ (asIso ((NDelta.overFunctor.{u} n).map ((initFunctor n).map
    ((takeFunctor (n + 1) m).map (toEnd K (Fin.natAdd (n + 1) i) ε))))) ⊗ᵢ
      asIso (SSet.stdSimplex.{u}.map ((takeFunctor (n + 1) m).map
        (toEnd K (Fin.natAdd (n + 1) i) ε) (Fin.last n)))).isIso_hom

variable {n : ℕ} {B : Type u} [Bicategory.{w, v} B]
  {π : rows B ⟶ (Functor.const _).obj NFin.{max u v w}}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max u v w} (n + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) n}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (hι : IsAlgRowsEmbedding π ι)

include hπ hι

/-- In the direction of the rows of a bicategory, cells of algebras extend from horns to simplices
with given source and target. -/
theorem hasCellLiftsAt_row {K : MultiSimplex (n + 1 + 1)} (hK : ∀ i, K i = ⦋1⦌) :
    HasCellLiftsAt (Y.obj (1 : ℕ)) K (Fin.natAdd (n + 1) 0) := by
  obtain rfl : K = fun _ => ⦋1⦌ := funext hK
  intro N j g S hS hg hgc hSc
  let K : MultiSimplex (n + 1 + 1) := fun _ => ⦋1⦌
  obtain ⟨l₀⟩ := nonempty_horn.{max u v w} j
  -- the row of the 2-cells, over the pairs of their sources and targets
  let V₀ := (rows B).obj (op fun _ => ⦋0⦌)
  let w (ε : Fin 2) : (fun _ : Fin 1 => ⦋0⦌) ⟶ (dropFunctor (n + 1) 1).obj K :=
    fun _ => SimplexCategory.δ ε
  let c (ε : Fin 2) : (rows B).obj (op ((dropFunctor (n + 1) 1).obj K)) ⟶ V₀ :=
    (rows B).map (w ε).op
  let r : (rows B).obj (op ((dropFunctor (n + 1) 1).obj K)) ⟶ V₀ ⊗ V₀ := lift (c 1) (c 0)
  have : SSet.InnerFibration r := innerFibration_ends B
  have : SSet.Quasicategory NFin.{max u v w} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{max u v w}))
  let q : V₀ ⟶ NFin.{max u v w} := π.app _
  have : SSet.InnerFibration q := (hπ _).1.1
  have := SSet.quasicategory_of_innerFibration q
  have := quasicategory_tensorObj V₀ V₀
  -- the endomorphisms of the row through its two ends
  let E (ε : Fin 2) : (rows B).obj (op ((dropFunctor (n + 1) 1).obj K)) ⟶ _ :=
    (rows B).map ((dropFunctor (n + 1) 1).map (toEnd K (Fin.natAdd (n + 1) 0) ε)).op
  let p : (dropFunctor (n + 1) 1).obj K ⟶ fun _ => ⦋0⦌ := fun _ => SimplexCategory.σ 0
  have hw (ε : Fin 2) : (dropFunctor (n + 1) 1).map (toEnd K (Fin.natAdd (n + 1) 0) ε) =
      p ≫ w ε := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    refine (if_pos rfl).trans ?_
    ext x
    fin_cases ε <;> fin_cases x <;> rfl
  have hE (ε : Fin 2) : E ε = c ε ≫ (rows B).map p.op :=
    (congrArg (fun t => (rows B).map (Quiver.Hom.op t)) (hw ε)).trans
      ((rows B).map_comp (w ε).op p.op)
  have hEc (ε : Fin 2) : E ε ≫ c ε = c ε := by
    have hp : w ε ≫ p ≫ w ε = w ε := by
      rw [← Category.assoc, show w ε ≫ p = 𝟙 _ from
        funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _, Category.id_comp]
    exact ((rows B).map_comp _ (w ε).op).symm.trans
      (congrArg (fun t => (rows B).map (Quiver.Hom.op t)) ((congrArg (w ε ≫ ·) (hw ε)).trans hp))
  have hcq (ε : Fin 2) : c ε ≫ q = π.app _ := (π.naturality _).trans (Category.comp_id _)
  have hgS (ε : Fin 2) : algHom ι g ≫ c ε = _ ◁ Λ[N + 1, j].ι ≫ algHom ι (S ε) ≫ c ε := by
    have h := algHom_comp_map_eq (ι := ι) (isIso_levelDomainMap_toEnd 0 ε)
      (x := g) (y := Λ[N + 1, j].ι ≫ S ε) (by rw [Category.assoc, hS, hg])
    rw [← hEc, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← algHom_comp]
    exact congrArg (· ≫ c ε) h
  have hd (i : Fin (n + 1)) (ε : Fin 2) :
      IsIso ((dropFunctor (n + 1) 1).map (toEnd K (Fin.castAdd 1 i) ε)) := by
    rw [dropFunctor_map_toEnd]
    infer_instance
  have hi {i : Fin (n + 1 + 1)} (h : i < Fin.natAdd (n + 1) 0) : ∃ i', Fin.castAdd 1 i' = i :=
    ⟨⟨i, h⟩, rfl⟩
  have hSW (ε : Fin 2) {d} {z} (hz : z ∈ (sidesBefore K (Fin.natAdd (n + 1) 0)).obj d) (l l') :
      (algHom ι (S ε)).app d (z, l) = (algHom ι (S ε)).app d (z, l') := by
    obtain ⟨i, h, ε', hz⟩ := mem_sidesBefore.1 hz
    have hc := (hSc i h ε ε').eq_const (Λ[N + 1, j].ι.app _ l₀)
    obtain ⟨i, rfl⟩ := hi h
    exact algHom_app_eq_of_comp_map (hd i ε') hc hz l l'
  let v : levelDomain.{max u v w} n 1 (1 : ℕ) K ⊗ (Δ[N + 1] : SSet.{max u v w}) ⟶ V₀ ⊗ V₀ :=
    lift (algHom ι (S 1) ≫ c 1) (algHom ι (S 0) ≫ c 0)
  obtain ⟨G, hGg, hGv, hGW⟩ := exists_extension_of_const hπ hι (r := r) (e := fst _ _ ≫ q)
    (v := v) (g := g) (W := sidesBefore K (Fin.natAdd (n + 1) 0))
    ((CartesianMonoidalCategory.lift_fst_assoc _ _ _).trans (hcq 1))
    ((CartesianMonoidalCategory.comp_lift _ _ _).trans ((congrArg₂ lift (hgS 1) (hgS 0)).trans
      (CartesianMonoidalCategory.comp_lift _ _ _).symm))
    ((CartesianMonoidalCategory.lift_fst_assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hcq 1)).trans (algHom_comp_proj hι _))))
    (fun d z hz l l' => by
      obtain ⟨i, h, ε, hz⟩ := mem_sidesBefore.1 hz
      have hc := (hgc i h ε).eq_const l₀
      obtain ⟨i, rfl⟩ := hi h
      exact algHom_app_eq_of_comp_map (hd i ε) hc hz l l')
    (fun d z hz l l' => Prod.ext (congrArg ((c 1).app d) (hSW 1 hz l l'))
      (congrArg ((c 0).app d) (hSW 0 hz l l'))) fun v => by
      obtain ⟨ε, rfl⟩ := (bijective_endOf.{max u v w} rfl).2 v
      rintro d _ ⟨x, rfl⟩
      exact mem_sidesBefore.2 ⟨Fin.castAdd 1 (Fin.last n), Fin.castSucc_lt_last _, ε,
        (inclAt _ (endOf _ ε)).app d x, congrArg (fun φ => φ.app d x)
          (inclAt_levelDomainMap_toEnd ε)⟩
  refine ⟨G, hGg, fun ε => ?_, fun i h ε => ?_⟩
  · have h : ∀ ε, algHom ι G ≫ c ε = algHom ι (S ε) ≫ c ε := by
      have h := (CartesianMonoidalCategory.comp_lift _ _ _).symm.trans hGv
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · exact (CartesianMonoidalCategory.lift_snd _ _).symm.trans
          ((congrArg (· ≫ snd _ _) h).trans (CartesianMonoidalCategory.lift_snd _ _))
      · exact (CartesianMonoidalCategory.lift_fst _ _).symm.trans
          ((congrArg (· ≫ fst _ _) h).trans (CartesianMonoidalCategory.lift_fst _ _))
    refine (comp_map_eq_of_algHom_comp_map_eq hι (y := S ε) ?_).trans (hS ε)
    exact (congrArg (_ ≫ ·) (hE ε)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (h ε)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (hE ε)).symm)))
  · rw [comp_map_eq_const hι (fun d z hz => hGW d z (mem_sidesBefore.2 ⟨i, h, ε, hz⟩))
      Λ[N + 1, j].ι l₀ (hGg.symm ▸ (hgc i h ε).eq_const l₀)]
    exact isConstantMap_const _

end ComparisonTheorems.TCPresentation
